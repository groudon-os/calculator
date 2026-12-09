-- Calculator.app controller (Kahlua Lua 5.5 — freestanding stdlib only)

local PI = 3.1415926535897932
local TWO_PI = 6.2831853071795864
local LN2 = 0.6931471805599453
local MAX_HISTORY = 24

local tokens = {}
local open_parens = 0
local current_input = "0"
local fresh_input = true
local has_error = false
local last_expr_str = ""
local extended_mode = false

local history = {}
local history_by_id = {}
local history_seq = 0

-- ---- Pure Lua Math Helpers (Kahlua exposes abs, min, max, floor, ceil) ----

local function calc_sqrt(x)
    if x < 0 then
        return nil
    end
    if x == 0 then
        return 0
    end
    local g = x
    if g < 1 then
        g = 1
    end
    for i = 1, 32 do
        g = 0.5 * (g + x / g)
    end
    return g
end

local function reduce_angle(x)
    local k = math.floor((x + PI) / TWO_PI)
    return x - k * TWO_PI
end

local function calc_sin(x)
    local r = reduce_angle(x)
    local term = r
    local sum = r
    local r2 = r * r
    for n = 1, 12 do
        term = -term * r2 / ((2 * n) * (2 * n + 1))
        sum = sum + term
    end
    if math.abs(sum) < 0.000000000001 then
        return 0
    end
    return sum
end

local function calc_cos(x)
    local r = reduce_angle(x)
    local term = 1.0
    local sum = 1.0
    local r2 = r * r
    for n = 1, 12 do
        term = -term * r2 / ((2 * n - 1) * (2 * n))
        sum = sum + term
    end
    if math.abs(sum) < 0.000000000001 then
        return 0
    end
    return sum
end

local function calc_tan(x)
    local c = calc_cos(x)
    if math.abs(c) < 0.000000000001 then
        return nil
    end
    local t = calc_sin(x) / c
    if math.abs(t) < 0.000000000001 then
        return 0
    end
    return t
end

local function calc_ln(x)
    if x <= 0 then
        return nil
    end
    local k = 0
    local m = x
    while m > 1.4142135623730951 do
        m = m * 0.5
        k = k + 1
    end
    while m < 0.7071067811865475 do
        m = m * 2.0
        k = k - 1
    end
    local t = (m - 1.0) / (m + 1.0)
    local t2 = t * t
    local p = t
    local sum = t
    for n = 1, 14 do
        p = p * t2
        sum = sum + p / (2 * n + 1)
    end
    local res = 2.0 * sum + k * LN2
    if math.abs(res) < 0.000000000001 then
        return 0
    end
    return res
end

-- ---- Formatting & Programmer Base Readout ----

local function format_num(v)
    if v == nil or v ~= v then
        return "Error"
    end
    if v == 1 / 0 or v == -1 / 0 then
        return "Error"
    end
    if math.abs(v) < 0.000000000001 then
        return "0"
    end
    local rounded = math.floor(v + 0.5)
    if v < 0 then
        rounded = math.ceil(v - 0.5)
    end
    if math.abs(v - rounded) < 0.0000000001 and math.abs(rounded) < 100000000000000 then
        if rounded == 0 then
            return "0"
        end
        return tostring(rounded)
    end
    local s = tostring(v)
    -- Strip trailing decimal zeros if plain decimal string
    if string.find(s, ".", 1, true) ~= nil and string.find(s, "e", 1, true) == nil and string.find(s, "E", 1, true) == nil then
        local n = string.len(s)
        while n > 1 and string.sub(s, n, n) == "0" do
            n = n - 1
        end
        if n > 1 and string.sub(s, n, n) == "." then
            n = n - 1
        end
        s = string.sub(s, 1, n)
    end
    if s == "-0" then
        return "0"
    end
    return s
end

local HEX_DIGITS = "0123456789ABCDEF"

local function format_base(n, base, prefix)
    if n == nil or n ~= n then
        return "---"
    end
    if math.abs(n) > 4503599627370495 then
        return "Overflow"
    end
    local neg = false
    local iv = 0
    if n < 0 then
        neg = true
        iv = math.floor(-n)
    else
        iv = math.floor(n)
    end
    if iv == 0 then
        return prefix .. "0"
    end
    local digits = {}
    while iv > 0 do
        local rem = iv % base
        table.insert(digits, string.sub(HEX_DIGITS, rem + 1, rem + 1))
        iv = math.floor(iv / base)
    end
    local rev = {}
    for i = #digits, 1, -1 do
        table.insert(rev, digits[i])
    end
    local out = prefix .. table.concat(rev)
    if neg then
        out = "-" .. out
    end
    return out
end

local function op_symbol(op)
    if op == "*" then return "×" end
    if op == "/" then return "÷" end
    if op == "-" then return "−" end
    return op
end

local function is_binary_op(tok)
    return tok == "+" or tok == "-" or tok == "*" or tok == "/"
end

local function build_expr_preview()
    if #tokens == 0 then
        return last_expr_str
    end
    local parts = {}
    for i = 1, #tokens do
        local tok = tokens[i]
        if is_binary_op(tok) then
            table.insert(parts, op_symbol(tok))
        elseif tok == "(" or tok == ")" then
            table.insert(parts, tok)
        else
            table.insert(parts, format_num(tok))
        end
    end
    if not fresh_input then
        table.insert(parts, current_input)
    end
    return table.concat(parts, " ")
end

local function update_display()
    if has_error then
        ui_set_text("result-display", "Error")
        ui_set_text("expr-display", last_expr_str)
        ui_set_text("prog-hex", "---")
        ui_set_text("prog-bin", "---")
        ui_set_text("prog-oct", "---")
        return
    end

    ui_set_text("result-display", current_input)
    local expr_text = build_expr_preview()
    if expr_text == "" then
        expr_text = " "
    end
    ui_set_text("expr-display", expr_text)

    local v = tonumber(current_input)
    ui_set_text("prog-hex", format_base(v, 16, "0x"))
    ui_set_text("prog-bin", format_base(v, 2, "0b"))
    ui_set_text("prog-oct", format_base(v, 8, "0o"))
end

-- ---- History Tape (Dynamic ui_clear + ui_add) ----

local function render_history()
    ui_clear("history-list")
    history_by_id = {}
    if #history == 0 then
        ui_add("history-list", {
            tag = "label",
            class = "caption history-empty",
            text = "History tape"
        })
        return
    end
    for i = 1, #history do
        local item = history[i]
        history_by_id[item.id] = item.result
        ui_add("history-list", {
            tag = "button",
            id = item.id,
            class = "flat history-row",
            text = item.expr .. " = " .. item.result,
            on_click = "on_history_click"
        })
    end
end

local function push_history(expr_str, result_str)
    history_seq = history_seq + 1
    table.insert(history, {
        id = "hist-" .. tostring(history_seq),
        expr = expr_str,
        result = result_str
    })
    while #history > MAX_HISTORY do
        table.remove(history, 1)
    end
    render_history()
    ui_scroll_to("history-scroll", -1)
end

function on_history_click(id)
    local val = history_by_id[id]
    if val == nil then
        return
    end
    has_error = false
    current_input = val
    fresh_input = true
    if #tokens == 0 then
        last_expr_str = "Restored from tape"
    end
    update_display()
end

function on_clear_history()
    history = {}
    render_history()
    ui_show_toast("History tape cleared")
end

-- ---- Expression Evaluation (Parentheses + Standard * / Precedence Over + -) ----

local function evaluate_flat(tok_list)
    if #tok_list == 0 then
        return 0, true
    end
    -- Pass 1: collapse * and /
    local pass1 = { tok_list[1] }
    local i = 2
    while i <= #tok_list do
        local op = tok_list[i]
        local rhs = tok_list[i + 1]
        if rhs == nil then
            break
        end
        if op == "*" then
            pass1[#pass1] = pass1[#pass1] * rhs
        elseif op == "/" then
            if rhs == 0 then
                return nil, false
            end
            pass1[#pass1] = pass1[#pass1] / rhs
        else
            table.insert(pass1, op)
            table.insert(pass1, rhs)
        end
        i = i + 2
    end

    -- Pass 2: collapse + and -
    local acc = pass1[1]
    local j = 2
    while j <= #pass1 do
        local op = pass1[j]
        local rhs = pass1[j + 1]
        if rhs == nil then
            break
        end
        if op == "+" then
            acc = acc + rhs
        elseif op == "-" then
            acc = acc - rhs
        end
        j = j + 2
    end
    return acc, true
end

local function evaluate_tokens(tok_list)
    if #tok_list == 0 then
        return 0, true
    end
    local work = {}
    for i = 1, #tok_list do
        work[i] = tok_list[i]
    end
    while true do
        local close_idx = nil
        for i = 1, #work do
            if work[i] == ")" then
                close_idx = i
                break
            end
        end
        if close_idx == nil then
            break
        end
        local open_idx = nil
        for i = close_idx - 1, 1, -1 do
            if work[i] == "(" then
                open_idx = i
                break
            end
        end
        if open_idx == nil then
            return nil, false
        end
        local inner = {}
        for i = open_idx + 1, close_idx - 1 do
            table.insert(inner, work[i])
        end
        if #inner == 0 then
            return nil, false
        end
        local sub_val, ok = evaluate_flat(inner)
        if not ok or sub_val == nil then
            return nil, false
        end
        local next_work = {}
        for i = 1, open_idx - 1 do
            table.insert(next_work, work[i])
        end
        table.insert(next_work, sub_val)
        for i = close_idx + 1, #work do
            table.insert(next_work, work[i])
        end
        work = next_work
    end
    return evaluate_flat(work)
end

-- ---- Input Actions ----

local function input_digit(d)
    if has_error then
        tokens = {}
        open_parens = 0
        has_error = false
        last_expr_str = ""
        current_input = d
        fresh_input = false
        update_display()
        return
    end
    if fresh_input then
        if #tokens == 0 then
            last_expr_str = ""
        elseif tokens[#tokens] == ")" then
            table.insert(tokens, "*")
        end
        current_input = d
        fresh_input = false
    elseif current_input == "0" then
        current_input = d
    elseif current_input == "-0" then
        current_input = "-" .. d
    elseif string.len(current_input) < 16 then
        current_input = current_input .. d
    end
    update_display()
end

local function input_decimal()
    if has_error then
        tokens = {}
        open_parens = 0
        has_error = false
        last_expr_str = ""
        current_input = "0."
        fresh_input = false
        update_display()
        return
    end
    if fresh_input then
        if #tokens == 0 then
            last_expr_str = ""
        elseif tokens[#tokens] == ")" then
            table.insert(tokens, "*")
        end
        current_input = "0."
        fresh_input = false
    elseif string.find(current_input, ".", 1, true) == nil then
        current_input = current_input .. "."
    end
    update_display()
end

local function input_open_paren()
    if has_error then
        tokens = {}
        open_parens = 0
        has_error = false
        last_expr_str = ""
        current_input = "0"
        fresh_input = true
    end
    if not fresh_input then
        local val = tonumber(current_input) or 0
        table.insert(tokens, val)
        table.insert(tokens, "*")
    elseif #tokens > 0 and tokens[#tokens] == ")" then
        table.insert(tokens, "*")
    elseif #tokens == 0 then
        last_expr_str = ""
    end
    table.insert(tokens, "(")
    open_parens = open_parens + 1
    fresh_input = true
    update_display()
end

local function input_close_paren()
    if has_error or open_parens <= 0 then
        return
    end
    local last_tok = tokens[#tokens]
    if not fresh_input then
        local val = tonumber(current_input) or 0
        table.insert(tokens, val)
    elseif last_tok == "(" or is_binary_op(last_tok) then
        local val = tonumber(current_input) or 0
        table.insert(tokens, val)
    end
    table.insert(tokens, ")")
    open_parens = open_parens - 1
    fresh_input = true
    update_display()
end

local function input_operator(op)
    if has_error then
        return
    end
    if fresh_input and #tokens >= 1 then
        local last_tok = tokens[#tokens]
        if is_binary_op(last_tok) then
            -- Replace trailing pending operator cleanly
            tokens[#tokens] = op
            update_display()
            return
        elseif last_tok == ")" then
            table.insert(tokens, op)
            update_display()
            return
        end
    end
    local val = tonumber(current_input) or 0
    table.insert(tokens, val)
    table.insert(tokens, op)
    fresh_input = true
    update_display()
end

local function commit_equals()
    if has_error then
        return
    end
    local val = tonumber(current_input) or 0
    local eval_list = {}
    for i = 1, #tokens do
        table.insert(eval_list, tokens[i])
    end
    if #eval_list == 0 or (not fresh_input) or eval_list[#eval_list] ~= ")" then
        table.insert(eval_list, val)
    end
    local rem_parens = open_parens
    while rem_parens > 0 do
        table.insert(eval_list, ")")
        rem_parens = rem_parens - 1
    end

    if #eval_list == 1 then
        last_expr_str = format_num(val) .. " ="
        current_input = format_num(val)
        fresh_input = true
        update_display()
        return
    end

    -- Format full expression string for tape & display
    local parts = {}
    for i = 1, #eval_list do
        local tok = eval_list[i]
        if is_binary_op(tok) then
            table.insert(parts, op_symbol(tok))
        elseif tok == "(" or tok == ")" then
            table.insert(parts, tok)
        else
            table.insert(parts, format_num(tok))
        end
    end
    local expr_str = table.concat(parts, " ")

    local res, ok = evaluate_tokens(eval_list)
    tokens = {}
    open_parens = 0
    fresh_input = true
    if not ok or res == nil then
        has_error = true
        last_expr_str = expr_str .. " ="
        update_display()
        return
    end

    local res_str = format_num(res)
    if res_str == "Error" then
        has_error = true
        last_expr_str = expr_str .. " ="
        update_display()
        return
    end

    last_expr_str = expr_str .. " ="
    current_input = res_str
    push_history(expr_str, res_str)
    update_display()
end

local function apply_unary(label, fn)
    if has_error then
        return
    end
    local v = tonumber(current_input) or 0
    local r = fn(v)
    if r == nil then
        has_error = true
        last_expr_str = label .. "(" .. format_num(v) .. ")"
        update_display()
        return
    end
    local expr_str = label .. "(" .. format_num(v) .. ")"
    local res_str = format_num(r)
    if res_str == "Error" then
        has_error = true
        last_expr_str = expr_str
        update_display()
        return
    end
    current_input = res_str
    fresh_input = true
    if #tokens == 0 then
        last_expr_str = expr_str .. " ="
        push_history(expr_str, res_str)
    end
    update_display()
end

-- ---- UI Callback Exports ----

function on_mode_change(idx)
    extended_mode = (idx == 1)
    if extended_mode then
        ui_remove_class("extended-panel", "hidden")
    else
        ui_add_class("extended-panel", "hidden")
    end
    if #history > 0 then
        ui_scroll_to("history-scroll", -1)
    end
end

function on_clear()
    tokens = {}
    open_parens = 0
    current_input = "0"
    fresh_input = true
    has_error = false
    last_expr_str = ""
    update_display()
end

function on_negate()
    if has_error then
        return
    end
    local v = tonumber(current_input) or 0
    if v ~= 0 then
        current_input = format_num(-v)
        update_display()
    end
end

function on_percent()
    if has_error then
        return
    end
    local v = tonumber(current_input) or 0
    current_input = format_num(v / 100.0)
    fresh_input = true
    update_display()
end

function on_backspace()
    if has_error then
        on_clear()
        return
    end
    if fresh_input then
        return
    end
    local n = string.len(current_input)
    if n <= 1 or (n == 2 and string.sub(current_input, 1, 1) == "-") then
        current_input = "0"
        fresh_input = true
    else
        current_input = string.sub(current_input, 1, n - 1)
    end
    update_display()
end

function on_copy_result()
    if has_error then
        ui_show_toast("Nothing to copy")
        return
    end
    ui_clipboard_copy(current_input)
    ui_show_toast("Copied " .. current_input)
end

function on_digit_0() input_digit("0") end
function on_digit_1() input_digit("1") end
function on_digit_2() input_digit("2") end
function on_digit_3() input_digit("3") end
function on_digit_4() input_digit("4") end
function on_digit_5() input_digit("5") end
function on_digit_6() input_digit("6") end
function on_digit_7() input_digit("7") end
function on_digit_8() input_digit("8") end
function on_digit_9() input_digit("9") end
function on_decimal() input_decimal() end

function on_op_add() input_operator("+") end
function on_op_sub() input_operator("-") end
function on_op_mul() input_operator("*") end
function on_op_div() input_operator("/") end
function on_equals() commit_equals() end

function on_fn_sin()  apply_unary("sin", calc_sin) end
function on_fn_cos()  apply_unary("cos", calc_cos) end
function on_fn_tan()  apply_unary("tan", calc_tan) end
function on_fn_sqrt() apply_unary("sqrt", calc_sqrt) end
function on_fn_sq()   apply_unary("sq", function(x) return x * x end) end
function on_fn_ln()   apply_unary("ln", calc_ln) end
function on_fn_inv()
    apply_unary("1/", function(x)
        if x == 0 then return nil end
        return 1.0 / x
    end)
end

function on_const_pi()
    has_error = false
    current_input = format_num(PI)
    fresh_input = false
    update_display()
end

-- Full Keyboard Input Handler
function on_key(key, mods)
    local m = mods or 0
    local shift = (m % 2) == 1
    local ctrl = (math.floor(m / 4) % 2) == 1

    if ctrl and key == "c" then
        on_copy_result()
        return
    end

    if shift and key == "=" then
        input_operator("+")
        return
    elseif shift and key == "8" then
        input_operator("*")
        return
    elseif shift and key == "5" then
        on_percent()
        return
    elseif shift and key == "9" then
        input_open_paren()
        return
    elseif shift and key == "0" then
        input_close_paren()
        return
    end

    if key >= "0" and key <= "9" and string.len(key) == 1 then
        input_digit(key)
    elseif key == "." then
        input_decimal()
    elseif key == "(" then
        input_open_paren()
    elseif key == ")" then
        input_close_paren()
    elseif key == "+" or key == "-" or key == "*" or key == "/" then
        input_operator(key)
    elseif key == "%" then
        on_percent()
    elseif key == "enter" or key == "=" then
        commit_equals()
    elseif key == "backspace" or key == "delete" then
        on_backspace()
    elseif key == "escape" or key == "c" then
        on_clear()
    elseif key == "x" then
        input_operator("*")
    elseif key == "p" then
        on_const_pi()
    elseif key == "r" then
        on_fn_sqrt()
    elseif key == "n" then
        on_negate()
    end
end

update_display()
