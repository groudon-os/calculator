-- Calculator.app — 1:1 elementary OS 8 Calculator (Kahlua Lua 5.5)
-- Uses ONLY Kahlua freestanding stdlib:
--   tostring, tonumber, type, math.{abs,min,max,floor,ceil},
--   string.{len,sub,find,lower,upper}, table.{insert,remove,concat}.

-- ============================================================================
-- 1. Constants & Locale Configuration
-- ============================================================================

local PI        = 3.1415926535897932
local TWO_PI    = 6.2831853071795864
local HALF_PI   = 1.5707963267948966
local E_CONST   = 2.7182818284590452
local LN2       = 0.6931471805599453
local LN10      = 2.3025850929940457
local SQRT2     = 1.4142135623730951
local SQRT_HALF = 0.7071067811865475
local DBL_EPS   = 2.220446049250313e-16

local POS_INF   = 1.0 / 0.0
local NEG_INF   = -1.0 / 0.0

local TWO_POW_64     = 18446744073709551616.0
local TWO_POW_32     = 4294967296.0
local TWO_POW_NEG64  = 5.4210108624275222e-20
local TWO_POW_NEG32  = 2.3283064365386963e-10

local MAX_SAFE_INT   = 4503599627370495
local MAX_HISTORY    = 64

local SYM_MUL   = "×"
local SYM_DIV   = "÷"
local SYM_MINUS = "−"
local SYM_PI    = "π"
local SYM_SQRT  = "√"

local decimal_symbol   = "."
local separator_symbol = ","

local BASE_W_BASIC    = 290
local BASE_W_EXTENDED = 574
local BASE_H_DEFAULT  = 338
local ERR_BAR_H       = 34
local BASE_STRIP_H    = 30

-- ============================================================================
-- 2. Application State
-- ============================================================================

local expr_value        = ""
local extended_mode     = false
local error_visible     = false
local base_strip_visible = false
local history_open      = false
local history_mode      = "result"   -- "result" (default) | "expr"
local selected_hist_idx = 0

local history           = {}         -- newest-first: { id, expr, result, value }
local history_seq       = 0

local memory_val        = 0.0
local has_memory        = false

local last_win_w        = BASE_W_BASIC
local last_win_h        = BASE_H_DEFAULT

-- ============================================================================
-- 3. Pure-Lua IEEE-754 Binary64 Math Core (Kahlua-Safe; Zero Float `^`)
-- ============================================================================

function is_nan(x)
    return x ~= x
end

function is_inf(x)
    return x == POS_INF or x == NEG_INF
end

function is_finite(x)
    return x ~= nil and x == x and x ~= POS_INF and x ~= NEG_INF
end

function clamp_eps(d)
    if d == nil or is_nan(d) then
        return nil, "Math domain error."
    end
    if is_inf(d) then
        return nil, "Result is too large."
    end
    if math.abs(d) < DBL_EPS then
        return 0.0, nil
    end
    return d, nil
end

function scale_pow2(val, k)
    if k == 0 or val == 0.0 then
        return val
    end
    -- Split large exponents so intermediate 2^k never overflows before multiplying
    if k > 512 then
        return scale_pow2(scale_pow2(val, 512), k - 512)
    elseif k < -512 then
        return scale_pow2(scale_pow2(val, -512), k + 512)
    end
    local base = 2.0
    local e = k
    if e < 0 then
        base = 0.5
        e = -e
    end
    local factor = 1.0
    while e > 0 do
        if (e % 2) == 1 then
            factor = factor * base
        end
        e = math.floor(e / 2)
        if e > 0 then
            base = base * base
        end
    end
    return val * factor
end

function calc_sqrt(x)
    if not is_finite(x) or x < 0.0 then
        return nil, "Math domain error."
    end
    if x == 0.0 then
        return 0.0, nil
    end
    local m = x
    local scale = 1.0
    while m >= TWO_POW_64 do
        m = m * TWO_POW_NEG64
        scale = scale * TWO_POW_32
    end
    while m < TWO_POW_NEG64 do
        m = m * TWO_POW_64
        scale = scale * TWO_POW_NEG32
    end
    while m >= 4.0 do
        m = m * 0.25
        scale = scale * 2.0
    end
    while m < 0.25 do
        m = m * 4.0
        scale = scale * 0.5
    end
    local g = 0.5 * (m + 1.0)
    for i = 1, 10 do
        g = 0.5 * (g + m / g)
    end
    return g * scale, nil
end

function calc_exp(x)
    if is_nan(x) then
        return nil, "Math domain error."
    end
    if x > 709.782712893384 then
        return nil, "Result is too large."
    end
    if x < -745.1332191019412 then
        return 0.0, nil
    end
    local k = math.floor(x / LN2 + 0.5)
    local r = x - k * LN2
    local term = 1.0
    local sum = 1.0
    for n = 1, 18 do
        term = term * r / n
        sum = sum + term
    end
    local res = scale_pow2(sum, k)
    if is_inf(res) then
        return nil, "Result is too large."
    end
    return res, nil
end

function calc_ln(x)
    if is_nan(x) or x <= 0.0 then
        return nil, "Math domain error."
    end
    if is_inf(x) then
        return nil, "Result is too large."
    end
    local m = x
    local k = 0
    while m >= TWO_POW_64 do
        m = m * TWO_POW_NEG64
        k = k + 64
    end
    while m < TWO_POW_NEG64 do
        m = m * TWO_POW_64
        k = k - 64
    end
    while m > SQRT2 do
        m = m * 0.5
        k = k + 1
    end
    while m < SQRT_HALF do
        m = m * 2.0
        k = k - 1
    end
    local t = (m - 1.0) / (m + 1.0)
    local t2 = t * t
    local p = t
    local sum = t
    for n = 1, 18 do
        p = p * t2
        sum = sum + p / (2 * n + 1)
    end
    return 2.0 * sum + k * LN2, nil
end

function calc_log10(x)
    local v, err = calc_ln(x)
    if err ~= nil then
        return nil, err
    end
    return v / LN10, nil
end

function calc_pow(a, b)
    a = a + 0.0
    b = b + 0.0
    if is_nan(a) or is_nan(b) then
        return nil, "Math domain error."
    end
    if b == 0.0 then
        return 1.0, nil
    end
    if a == 1.0 then
        return 1.0, nil
    end
    if a == 0.0 then
        if b < 0.0 then
            return nil, "Cannot divide by zero."
        end
        return 0.0, nil
    end
    if is_inf(a) or is_inf(b) then
        return nil, "Result is too large."
    end

    -- Exact integer exponent fast-path (supports negative bases like -.25^2 = 0.0625)
    local is_int_exp = (b == math.floor(b))
    if is_int_exp and math.abs(b) <= 4096 then
        local neg = (b < 0.0)
        local e = neg and -b or b
        local base = a
        local res = 1.0
        while e > 0 do
            if (e % 2) == 1 then
                res = res * base
                if is_inf(res) then
                    if neg then
                        return 0.0, nil
                    end
                    return nil, "Result is too large."
                end
            end
            e = math.floor(e / 2)
            if e > 0 then
                base = base * base
                if is_inf(base) then
                    if neg then
                        return 0.0, nil
                    end
                    return nil, "Result is too large."
                end
            end
        end
        if neg then
            res = 1.0 / res
            if is_inf(res) then
                return nil, "Result is too large."
            end
        end
        return res, nil
    end

    -- General fractional or large exponent
    if a < 0.0 then
        if not is_int_exp then
            return nil, "Math domain error."
        end
        local lna, lerr = calc_ln(-a)
        if lerr ~= nil then
            return nil, lerr
        end
        local mag, eerr = calc_exp(b * lna)
        if eerr ~= nil then
            return nil, eerr
        end
        if (math.abs(b) % 2) == 1 then
            return -mag, nil
        end
        return mag, nil
    end

    local lna, lerr = calc_ln(a)
    if lerr ~= nil then
        return nil, lerr
    end
    return calc_exp(b * lna)
end

function calc_fmod(a, b)
    if is_nan(a) or is_nan(b) then
        return nil, "Math domain error."
    end
    if b == 0.0 then
        return nil, "Cannot divide by zero."
    end
    local q = a / b
    if not is_finite(q) then
        return nil, "Math domain error."
    end
    if q >= 0.0 then
        q = math.floor(q)
    else
        q = math.ceil(q)
    end
    return a - q * b, nil
end

function reduce_angle(x)
    local k = math.floor((x + PI) / TWO_PI)
    return x - k * TWO_PI
end

function calc_sin(x)
    if not is_finite(x) then
        return nil, "Math domain error."
    end
    local r = reduce_angle(x)
    local term = r
    local sum = r
    local r2 = r * r
    for n = 1, 16 do
        term = -term * r2 / ((2 * n) * (2 * n + 1))
        sum = sum + term
    end
    return clamp_eps(sum)
end

function calc_cos(x)
    if not is_finite(x) then
        return nil, "Math domain error."
    end
    local r = reduce_angle(x)
    local term = 1.0
    local sum = 1.0
    local r2 = r * r
    for n = 1, 16 do
        term = -term * r2 / ((2 * n - 1) * (2 * n))
        sum = sum + term
    end
    return clamp_eps(sum)
end

function calc_tan(x)
    local s, serr = calc_sin(x)
    if serr ~= nil then
        return nil, serr
    end
    local c, cerr = calc_cos(x)
    if cerr ~= nil then
        return nil, cerr
    end
    if math.abs(c) < 1e-14 then
        return nil, "Math domain error."
    end
    return clamp_eps(s / c)
end

function calc_sinh(x)
    if not is_finite(x) then
        return nil, "Math domain error."
    end
    local ax = math.abs(x)
    if ax > 710.4758600739439 then
        return nil, "Result is too large."
    end
    if ax < 1e-4 then
        local x2 = x * x
        return clamp_eps(x * (1.0 + x2 / 6.0 + (x2 * x2) / 120.0))
    end
    if ax > 709.0 then
        local mag, err = calc_exp(ax - LN2)
        if err ~= nil then
            return nil, err
        end
        return (x < 0.0) and -mag or mag, nil
    end
    local ep, err = calc_exp(x)
    if err ~= nil then
        return nil, err
    end
    return clamp_eps(0.5 * (ep - 1.0 / ep))
end

function calc_cosh(x)
    if not is_finite(x) then
        return nil, "Math domain error."
    end
    local ax = math.abs(x)
    if ax > 710.4758600739439 then
        return nil, "Result is too large."
    end
    if ax > 709.0 then
        return calc_exp(ax - LN2)
    end
    local ep, err = calc_exp(x)
    if err ~= nil then
        return nil, err
    end
    return clamp_eps(0.5 * (ep + 1.0 / ep))
end

function calc_tanh(x)
    if is_nan(x) then
        return nil, "Math domain error."
    end
    if x > 20.0 then
        return 1.0, nil
    end
    if x < -20.0 then
        return -1.0, nil
    end
    if math.abs(x) < 1e-4 then
        local x2 = x * x
        return clamp_eps(x * (1.0 - x2 / 3.0 + (2.0 * x2 * x2) / 15.0))
    end
    local e2, err = calc_exp(2.0 * x)
    if err ~= nil then
        return nil, err
    end
    return clamp_eps((e2 - 1.0) / (e2 + 1.0))
end

function calc_atan(x)
    if is_nan(x) then
        return nil, "Math domain error."
    end
    if x == POS_INF then
        return HALF_PI, nil
    end
    if x == NEG_INF then
        return -HALF_PI, nil
    end
    local neg = (x < 0.0)
    local a = neg and -x or x
    local inv = false
    if a > 1.0 then
        a = 1.0 / a
        inv = true
    end
    -- Two half-angle reductions bring |a| <= 0.1989 for ultra-fast convergence
    local s1 = calc_sqrt(1.0 + a * a)
    a = a / (1.0 + s1)
    local s2 = calc_sqrt(1.0 + a * a)
    a = a / (1.0 + s2)

    local a2 = a * a
    local p = a
    local sum = a
    for n = 1, 14 do
        p = -p * a2
        sum = sum + p / (2 * n + 1)
    end
    local res = 4.0 * sum
    if inv then
        res = HALF_PI - res
    end
    if neg then
        res = -res
    end
    return clamp_eps(res)
end

function calc_asin(x)
    if not is_finite(x) or x < -1.0 or x > 1.0 then
        return nil, "Math domain error."
    end
    if x == 1.0 then
        return HALF_PI, nil
    end
    if x == -1.0 then
        return -HALF_PI, nil
    end
    local denom, err = calc_sqrt(1.0 - x * x)
    if err ~= nil then
        return nil, err
    end
    return calc_atan(x / denom)
end

function calc_acos(x)
    local a, err = calc_asin(x)
    if err ~= nil then
        return nil, err
    end
    return clamp_eps(HALF_PI - a)
end

local FUNC_TABLE = {
    sin  = calc_sin,
    cos  = calc_cos,
    tan  = calc_tan,
    sinh = calc_sinh,
    cosh = calc_cosh,
    tanh = calc_tanh,
    asin = calc_asin,
    acos = calc_acos,
    atan = calc_atan,
    log  = calc_log10,
    ln   = calc_ln,
    exp  = calc_exp,
    sqrt = calc_sqrt,
}

-- ============================================================================
-- 4. Number & Base Formatting (Fixed-9 Rounded, Stripped Zeros, Grouped)
-- ============================================================================

local DIGITS_STR = "0123456789"
local HEX_DIGITS = "0123456789ABCDEF"

function format_uint_grouped(n, sep)
    if n == 0 then
        return "0"
    end
    local parts = {}
    local count = 0
    local v = n
    while v > 0 do
        if count > 0 and (count % 3) == 0 and sep ~= "" then
            table.insert(parts, sep)
        end
        local d = v % 10
        table.insert(parts, string.sub(DIGITS_STR, d + 1, d + 1))
        v = math.floor(v / 10)
        count = count + 1
    end
    local rev = {}
    for i = #parts, 1, -1 do
        table.insert(rev, parts[i])
    end
    return table.concat(rev)
end

function format_frac9(frac_scaled)
    if frac_scaled <= 0 then
        return ""
    end
    local digits = {}
    local v = frac_scaled
    for i = 1, 9 do
        local d = v % 10
        digits[10 - i] = string.sub(DIGITS_STR, d + 1, d + 1)
        v = math.floor(v / 10)
    end
    local last = 9
    while last > 0 and digits[last] == "0" do
        last = last - 1
    end
    if last == 0 then
        return ""
    end
    local out = {}
    for i = 1, last do
        out[i] = digits[i]
    end
    return table.concat(out)
end

function format_fixed9_parts(av, sep)
    local int_part = math.floor(av)
    local frac = av - int_part
    local frac_scaled = math.floor(frac * 1000000000.0 + 0.5)
    if frac_scaled >= 1000000000 then
        int_part = int_part + 1
        frac_scaled = frac_scaled - 1000000000
    end
    if int_part == 0 and frac_scaled == 0 then
        return "0"
    end
    local out = format_uint_grouped(int_part, sep)
    local fs = format_frac9(frac_scaled)
    if fs ~= "" then
        out = out .. decimal_symbol .. fs
    end
    return out
end

function format_number(v)
    if not is_finite(v) then
        return nil
    end
    if v == 0.0 or math.abs(v) < DBL_EPS then
        return "0"
    end
    local neg = (v < 0.0)
    local av = neg and -v or v

    if av >= 1e15 then
        local exp = 0
        local m = av
        while m >= 10.0 do
            m = m / 10.0
            exp = exp + 1
        end
        local ms = format_fixed9_parts(m, "")
        local out = ms .. "E" .. tostring(exp)
        if neg then
            return "-" .. out
        end
        return out
    end

    local out = format_fixed9_parts(av, separator_symbol)
    if neg and out ~= "0" then
        return "-" .. out
    end
    return out
end

function format_base(n, base, prefix)
    if not is_finite(n) or math.abs(n) > MAX_SAFE_INT then
        return "---"
    end
    local neg = (n < 0.0)
    local iv = neg and math.floor(-n) or math.floor(n)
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

-- ============================================================================
-- 5. Deterministic 4-Stage Expression Evaluator
--    Stage 1: Preprocess (strip whitespace & thousands separators)
--    Stage 2: UTF-8 Lexer + Unary Classification + Implicit Multiplication
--    Stage 3: Shunting-Yard (5 operator levels + prefix functions/negation)
--    Stage 4: Postfix RPN Evaluation & Error Checking
-- ============================================================================

function is_ascii_digit(ch)
    return ch >= "0" and ch <= "9"
end

function is_ascii_alpha(ch)
    return (ch >= "a" and ch <= "z") or (ch >= "A" and ch <= "Z")
end

function utf8_char_len(s, i)
    local c = string.sub(s, i, i)
    if c < "\x80" then
        return 1
    elseif c < "\xE0" then
        return 2
    elseif c < "\xF0" then
        return 3
    else
        return 4
    end
end

function trim_spaces(s)
    local len = string.len(s)
    local i = 1
    while i <= len do
        local c = string.sub(s, i, i)
        if c == " " or c == "\t" or c == "\r" or c == "\n" then
            i = i + 1
        else
            break
        end
    end
    local j = len
    while j >= i do
        local c = string.sub(s, j, j)
        if c == " " or c == "\t" or c == "\r" or c == "\n" then
            j = j - 1
        else
            break
        end
    end
    if i > j then
        return ""
    end
    return string.sub(s, i, j)
end

-- Stage 1: Remove spaces & thousands separator
function preprocess_expr(raw)
    local parts = {}
    local len = string.len(raw)
    local sep_len = string.len(separator_symbol)
    local i = 1
    while i <= len do
        local ch = string.sub(raw, i, i)
        if ch == " " or ch == "\t" or ch == "\r" or ch == "\n" then
            i = i + 1
        elseif sep_len > 0 and string.sub(raw, i, i + sep_len - 1) == separator_symbol then
            i = i + sep_len
        else
            table.insert(parts, ch)
            i = i + 1
        end
    end
    return table.concat(parts)
end

-- Stage 2A: Raw UTF-8 lexical scan
function lex_raw(s)
    local raw_tokens = {}
    local len = string.len(s)
    local dec_len = string.len(decimal_symbol)
    local i = 1

    while i <= len do
        local ch = string.sub(s, i, i)

        -- Numeric literal (digits and/or leading decimal)
        if is_ascii_digit(ch) or (dec_len > 0 and string.sub(s, i, i + dec_len - 1) == decimal_symbol) then
            local num_parts = {}
            local dot_count = 0
            local digit_count = 0
            while i <= len do
                local c = string.sub(s, i, i)
                if is_ascii_digit(c) then
                    table.insert(num_parts, c)
                    digit_count = digit_count + 1
                    i = i + 1
                elseif dec_len > 0 and string.sub(s, i, i + dec_len - 1) == decimal_symbol then
                    table.insert(num_parts, ".")
                    dot_count = dot_count + 1
                    i = i + dec_len
                else
                    break
                end
            end
            if dot_count > 1 or digit_count == 0 then
                return nil, "Invalid number format."
            end
            local num_str = table.concat(num_parts)
            if string.sub(num_str, 1, 1) == "." then
                num_str = "0" .. num_str
            end
            local num_val = tonumber(num_str)
            if num_val == nil then
                return nil, "Invalid number format."
            end
            table.insert(raw_tokens, { kind = "NUM", val = num_val + 0.0 })

        -- Multi-byte UTF-8 math operators / constants / functions
        elseif string.sub(s, i, i + 1) == SYM_MUL then
            table.insert(raw_tokens, { kind = "OP", val = "*" })
            i = i + 2
        elseif string.sub(s, i, i + 1) == SYM_DIV then
            table.insert(raw_tokens, { kind = "OP", val = "/" })
            i = i + 2
        elseif string.sub(s, i, i + 2) == SYM_MINUS then
            table.insert(raw_tokens, { kind = "OP", val = "-" })
            i = i + 3
        elseif string.sub(s, i, i + 1) == SYM_PI then
            table.insert(raw_tokens, { kind = "CONST", val = PI })
            i = i + 2
        elseif string.sub(s, i, i + 2) == SYM_SQRT then
            table.insert(raw_tokens, { kind = "FUNC", val = "sqrt" })
            i = i + 3

        -- ASCII single-char operators & parentheses
        elseif ch == "+" or ch == "-" or ch == "*" or ch == "/" or ch == "^" or ch == "%" then
            table.insert(raw_tokens, { kind = "OP", val = ch })
            i = i + 1
        elseif ch == "(" then
            table.insert(raw_tokens, { kind = "LPAREN", val = "(" })
            i = i + 1
        elseif ch == ")" then
            table.insert(raw_tokens, { kind = "RPAREN", val = ")" })
            i = i + 1

        -- Case-sensitive maximal-munch alphabetic identifiers
        elseif is_ascii_alpha(ch) then
            local start_i = i
            while i <= len and is_ascii_alpha(string.sub(s, i, i)) do
                i = i + 1
            end
            local id = string.sub(s, start_i, i - 1)
            if id == "mod" or id == "E" then
                table.insert(raw_tokens, { kind = "OP", val = id })
            elseif FUNC_TABLE[id] ~= nil then
                -- Allow keyboard-typed `log10(...)` alias seamlessly alongside `log(...)`
                if id == "log" and string.sub(s, i, i + 2) == "10(" then
                    i = i + 2
                end
                table.insert(raw_tokens, { kind = "FUNC", val = id })
            elseif id == "pi" then
                table.insert(raw_tokens, { kind = "CONST", val = PI })
            elseif id == "e" then
                table.insert(raw_tokens, { kind = "CONST", val = E_CONST })
            else
                return nil, "'" .. id .. "' is invalid."
            end

        -- Unrecognized character
        else
            local clen = utf8_char_len(s, i)
            local unk = string.sub(s, i, i + clen - 1)
            return nil, "'" .. unk .. "' is unknown."
        end
    end

    return raw_tokens, nil
end

function ends_value(tok)
    if tok == nil then
        return false
    end
    return tok.kind == "NUM" or tok.kind == "CONST" or tok.kind == "RPAREN"
        or (tok.kind == "OP" and tok.val == "%")
end

function starts_primary(tok)
    return tok.kind == "NUM" or tok.kind == "CONST" or tok.kind == "FUNC" or tok.kind == "LPAREN"
end

-- Stage 2B: Unary minus classification, implicit multiplication & paren balance
function normalize_tokens(raw_tokens)
    local out = {}
    local depth = 0
    local n = #raw_tokens
    local idx = 1

    while idx <= n do
        local tok = raw_tokens[idx]
        local prev = out[#out]

        -- Classify unary minus (`-` / `−`)
        if tok.kind == "OP" and tok.val == "-" then
            local is_unary = (prev == nil)
                or (prev.kind == "LPAREN")
                or (prev.kind == "FUNC")
                or (prev.kind == "NEG")
                or (prev.kind == "OP" and prev.val ~= "%")
            if is_unary then
                local nxt = raw_tokens[idx + 1]
                if nxt ~= nil and nxt.kind == "NUM" then
                    -- Fuse sign directly into literal (`-.25^2 = 0.0625`, `3456^-0.5`, `14E-2`)
                    table.insert(out, { kind = "NUM", val = -nxt.val })
                    idx = idx + 2
                else
                    -- Unary negation before constant, function, group, or chained unary `-`
                    table.insert(out, { kind = "NEG", val = "neg" })
                    idx = idx + 1
                end
            else
                table.insert(out, tok)
                idx = idx + 1
            end
        else
            -- Check parentheses
            if tok.kind == "LPAREN" then
                depth = depth + 1
            elseif tok.kind == "RPAREN" then
                depth = depth - 1
                if depth < 0 then
                    return nil, "Mismatched parenthesis."
                end
                if prev ~= nil and prev.kind == "LPAREN" then
                    return nil, "Malformed expression."
                end
            end

            -- Validate postfix `%` and binary operators
            if tok.kind == "OP" then
                if not ends_value(prev) then
                    return nil, "Malformed expression."
                end
            end

            -- Implicit multiplication (`2(3+4)`, `(2+3)(4+5)`, `2π`, `50%(200)`, `2√4`)
            if ends_value(prev) and starts_primary(tok) then
                table.insert(out, { kind = "OP", val = "*" })
            end

            table.insert(out, tok)
            idx = idx + 1
        end
    end

    if depth ~= 0 then
        return nil, "Mismatched parenthesis."
    end
    return out, nil
end

-- Stage 3: Shunting-Yard (Infix -> RPN)
local OP_PREC = {
    ["+"]   = 1,
    ["-"]   = 1,
    ["*"]   = 2,
    ["/"]   = 2,
    ["mod"] = 2,
    ["^"]   = 3,
    ["E"]   = 4,
    ["%"]   = 5,
}

function tok_prec(tok)
    if tok.kind == "FUNC" or tok.kind == "NEG" then
        return 6
    end
    if tok.kind == "OP" then
        return OP_PREC[tok.val] or 0
    end
    return 0
end

function tok_right_assoc(tok)
    if tok.kind == "FUNC" or tok.kind == "NEG" then
        return true
    end
    if tok.kind == "OP" then
        return tok.val == "^" or tok.val == "E"
    end
    return false
end

function to_rpn(tokens)
    local rpn = {}
    local ops = {}

    for i = 1, #tokens do
        local tok = tokens[i]
        if tok.kind == "NUM" or tok.kind == "CONST" then
            table.insert(rpn, tok)
        elseif tok.kind == "FUNC" or tok.kind == "NEG" then
            table.insert(ops, tok)
        elseif tok.kind == "OP" then
            local p = tok_prec(tok)
            local ra = tok_right_assoc(tok)
            while #ops > 0 do
                local top = ops[#ops]
                if top.kind == "LPAREN" then
                    break
                end
                local tp = tok_prec(top)
                if (not ra and tp >= p) or (ra and tp > p) then
                    table.insert(rpn, table.remove(ops))
                else
                    break
                end
            end
            table.insert(ops, tok)
        elseif tok.kind == "LPAREN" then
            table.insert(ops, tok)
        elseif tok.kind == "RPAREN" then
            local found_lp = false
            while #ops > 0 do
                local top = table.remove(ops)
                if top.kind == "LPAREN" then
                    found_lp = true
                    break
                end
                table.insert(rpn, top)
            end
            if not found_lp then
                return nil, "Mismatched parenthesis."
            end
            -- Immediately apply enclosing function if present (e.g. sin(0.123)^2)
            if #ops > 0 and ops[#ops].kind == "FUNC" then
                table.insert(rpn, table.remove(ops))
            end
        end
    end

    while #ops > 0 do
        local top = table.remove(ops)
        if top.kind == "LPAREN" or top.kind == "RPAREN" then
            return nil, "Mismatched parenthesis."
        end
        table.insert(rpn, top)
    end

    return rpn, nil
end

-- Stage 4: Postfix RPN evaluation
function eval_rpn(rpn)
    local stack = {}

    for i = 1, #rpn do
        local tok = rpn[i]
        if tok.kind == "NUM" or tok.kind == "CONST" then
            table.insert(stack, tok.val)
        elseif tok.kind == "NEG" then
            if #stack < 1 then
                return nil, "Malformed expression."
            end
            local a = table.remove(stack)
            local res, err = clamp_eps(-a)
            if err ~= nil then
                return nil, err
            end
            table.insert(stack, res)
        elseif tok.kind == "FUNC" then
            if #stack < 1 then
                return nil, "Malformed expression."
            end
            local a = table.remove(stack)
            local fn = FUNC_TABLE[tok.val]
            if fn == nil then
                return nil, "'" .. tok.val .. "' is invalid."
            end
            local raw_res, err = fn(a)
            if err ~= nil then
                return nil, err
            end
            local res, cerr = clamp_eps(raw_res)
            if cerr ~= nil then
                return nil, cerr
            end
            table.insert(stack, res)
        elseif tok.kind == "OP" then
            local op = tok.val
            if op == "%" then
                if #stack < 1 then
                    return nil, "Malformed expression."
                end
                local a = table.remove(stack)
                local res, cerr = clamp_eps(a / 100.0)
                if cerr ~= nil then
                    return nil, cerr
                end
                table.insert(stack, res)
            else
                if #stack < 2 then
                    return nil, "Malformed expression."
                end
                local b = table.remove(stack)
                local a = table.remove(stack)
                local raw_res = nil
                local err = nil

                if op == "+" then
                    raw_res = a + b
                elseif op == "-" then
                    raw_res = a - b
                elseif op == "*" then
                    raw_res = a * b
                elseif op == "/" then
                    if b == 0.0 then
                        return nil, "Cannot divide by zero."
                    end
                    raw_res = a / b
                elseif op == "mod" then
                    raw_res, err = calc_fmod(a, b)
                elseif op == "^" then
                    raw_res, err = calc_pow(a, b)
                elseif op == "E" then
                    local p10, perr = calc_pow(10.0, b)
                    if perr ~= nil then
                        return nil, perr
                    end
                    raw_res = a * p10
                else
                    return nil, "Malformed expression."
                end

                if err ~= nil then
                    return nil, err
                end
                local res, cerr = clamp_eps(raw_res)
                if cerr ~= nil then
                    return nil, cerr
                end
                table.insert(stack, res)
            end
        end
    end

    if #stack ~= 1 then
        return nil, "Malformed expression."
    end
    return stack[1], nil
end

function evaluate_expression(raw)
    local clean = preprocess_expr(raw)
    if clean == "" then
        return nil, nil, nil
    end
    local raw_tokens, lerr = lex_raw(clean)
    if lerr ~= nil then
        return nil, nil, lerr
    end
    local norm_tokens, nerr = normalize_tokens(raw_tokens)
    if nerr ~= nil then
        return nil, nil, nerr
    end
    local rpn, perr = to_rpn(norm_tokens)
    if perr ~= nil then
        return nil, nil, perr
    end
    local val, eerr = eval_rpn(rpn)
    if eerr ~= nil then
        return nil, nil, eerr
    end
    local formatted = format_number(val)
    if formatted == nil then
        return nil, nil, "Result is too large."
    end
    return val, formatted, nil
end

-- ============================================================================
-- 6. Window Geometry, Error InfoBar & Compact Base Readout Sync
-- ============================================================================

function sync_window_size()
    local w = extended_mode and BASE_W_EXTENDED or BASE_W_BASIC
    local h = BASE_H_DEFAULT
    if error_visible then
        h = h + ERR_BAR_H
    end
    if extended_mode and base_strip_visible and not error_visible then
        h = h + BASE_STRIP_H
    end
    if w ~= last_win_w or h ~= last_win_h then
        last_win_w = w
        last_win_h = h
        ui_set_window_size(w, h)
    end
end

function set_base_strip_visible(show)
    if show and not base_strip_visible then
        base_strip_visible = true
        ui_remove_class("base-strip", "hidden")
        sync_window_size()
    elseif (not show) and base_strip_visible then
        base_strip_visible = false
        ui_add_class("base-strip", "hidden")
        sync_window_size()
    end
end

function update_base_strip(known_val)
    if (not extended_mode) or error_visible then
        set_base_strip_visible(false)
        return
    end

    local v = known_val
    if v == nil then
        local clean = preprocess_expr(expr_value)
        if clean == "" then
            set_base_strip_visible(false)
            return
        end
        if decimal_symbol ~= "." then
            local parts = {}
            local slen = string.len(clean)
            for i = 1, slen do
                local c = string.sub(clean, i, i)
                table.insert(parts, (c == decimal_symbol) and "." or c)
            end
            clean = table.concat(parts)
        end
        v = tonumber(clean)
    end

    if v ~= nil and is_finite(v) and v == math.floor(v) and math.abs(v) <= MAX_SAFE_INT then
        ui_set_text("base-hex", format_base(v, 16, "0x"))
        ui_set_text("base-oct", format_base(v, 8, "0o"))
        ui_set_text("base-bin", format_base(v, 2, "0b"))
        set_base_strip_visible(true)
    else
        set_base_strip_visible(false)
    end
end

function show_error(msg)
    ui_set_text("error-label", msg)
    if not error_visible then
        error_visible = true
        ui_remove_class("error-bar", "hidden")
    end
    set_base_strip_visible(false)
    sync_window_size()
end

function hide_error()
    if error_visible then
        error_visible = false
        ui_add_class("error-bar", "hidden")
        sync_window_size()
    end
end

-- ============================================================================
-- 7. History Sheet Management
-- ============================================================================

function sync_history_buttons()
    local empty = (#history == 0)
    ui_set_disabled("btn-history", empty)
    ui_set_disabled("btn-ans", empty)
    ui_set_disabled("btn-gt", empty)
end

function render_history()
    ui_clear("history-list")
    if #history == 0 then
        selected_hist_idx = 0
        return
    end
    if selected_hist_idx < 1 or selected_hist_idx > #history then
        selected_hist_idx = 1
    end
    for i = 1, #history do
        local item = history[i]
        local row_id = ui_add("history-list", {
            tag = "box",
            id = item.id,
            class = "row between history-item",
            checked = (i == selected_hist_idx),
            on_click = "on_history_select",
            on_double_click = "on_history_dblclick",
        })
        if row_id ~= nil then
            ui_add(row_id, {
                tag = "label",
                class = "history-expr",
                text = item.expr,
            })
            ui_add(row_id, {
                tag = "label",
                class = "history-res",
                text = item.result,
            })
        end
    end
end

function push_history(expr_str, result_str, num_val)
    history_seq = history_seq + 1
    table.insert(history, 1, {
        id = "hist-" .. tostring(history_seq),
        expr = expr_str,
        result = result_str,
        value = num_val,
    })
    while #history > MAX_HISTORY do
        table.remove(history)
    end
    selected_hist_idx = 1
    sync_history_buttons()
    if history_open then
        render_history()
    end
end

function find_history_idx_by_id(row_id)
    for i = 1, #history do
        if history[i].id == row_id then
            return i
        end
    end
    return nil
end

function close_history_sheet()
    if history_open then
        history_open = false
        ui_add_class("history-sheet", "hidden")
        ui_remove_class("btn-history", "active")
    end
    ui_focus("expr-entry")
end

-- ============================================================================
-- 8. Expression Editing Helpers
-- ============================================================================

function insert_token(tok)
    hide_error()
    local updated = ui_text_insert("expr-entry", tok)
    if updated ~= nil then
        expr_value = updated
    else
        expr_value = expr_value .. tok
        ui_set_value("expr-entry", expr_value)
        ui_focus("expr-entry")
    end
    update_base_strip(nil)
end

function wrap_function(fn_tok)
    hide_error()
    local updated = ui_text_wrap("expr-entry", fn_tok .. "(", ")")
    if updated ~= nil then
        expr_value = updated
    else
        expr_value = expr_value .. fn_tok .. "()"
        ui_set_value("expr-entry", expr_value)
        ui_focus("expr-entry")
    end
    update_base_strip(nil)
end

function normalize_typed_string(val, is_single_char_add)
    local parts = {}
    local changed = false
    local has_eq = false
    local len = string.len(val)
    for i = 1, len do
        local c = string.sub(val, i, i)
        if c == "=" then
            has_eq = true
            changed = true
        elseif c == "*" then
            table.insert(parts, SYM_MUL)
            changed = true
        elseif c == "/" then
            table.insert(parts, SYM_DIV)
            changed = true
        elseif is_single_char_add and c == "," and decimal_symbol == "." then
            table.insert(parts, ".")
            changed = true
        else
            table.insert(parts, c)
        end
    end
    return table.concat(parts), changed, has_eq
end

-- ============================================================================
-- 9. Public UI Callbacks (HeaderBar, Entry, Basic & Extended Keypads, History)
-- ============================================================================

function on_appearance_changed(theme, accent, scale_q16)
    if theme == 1 then
        ui_add_class("error-bar", "dark")
    else
        ui_remove_class("error-bar", "dark")
    end
end

function on_expr_input(val, id)
    hide_error()
    local s = val or ""
    local is_single_add = (string.len(s) == string.len(expr_value) + 1)
    local norm, changed, has_eq = normalize_typed_string(s, is_single_add)
    expr_value = norm
    if changed then
        ui_set_value("expr-entry", expr_value)
        ui_focus("expr-entry")
    end
    if has_eq then
        on_equals()
        return
    end
    update_base_strip(nil)
end

function on_equals()
    local raw = expr_value
    if trim_spaces(raw) == "" then
        hide_error()
        update_base_strip(nil)
        ui_focus("expr-entry")
        return
    end

    local val, formatted, err = evaluate_expression(raw)
    if err ~= nil then
        show_error(err)
        ui_focus("expr-entry")
        return
    end

    hide_error()
    if formatted ~= raw then
        push_history(raw, formatted, val)
        expr_value = formatted
        ui_set_value("expr-entry", expr_value)
    end
    ui_focus("expr-entry")
    update_base_strip(val)
end

function on_clear()
    expr_value = ""
    ui_set_value("expr-entry", "")
    hide_error()
    set_base_strip_visible(false)
    ui_focus("expr-entry")
end

function on_backspace()
    hide_error()
    local updated = ui_text_backspace("expr-entry")
    if updated ~= nil then
        expr_value = updated
    end
    update_base_strip(nil)
end

function on_toggle_extended()
    extended_mode = not extended_mode
    if extended_mode then
        ui_remove_class("extended-grid", "hidden")
        ui_add_class("btn-extended", "active")
        ui_set_tooltip("btn-extended", "Hide extended functionality (Ctrl+E)")
        update_base_strip(nil)
    else
        ui_add_class("extended-grid", "hidden")
        ui_remove_class("btn-extended", "active")
        ui_set_tooltip("btn-extended", "Show extended functionality (Ctrl+E)")
        set_base_strip_visible(false)
    end
    sync_window_size()
    ui_focus("expr-entry")
end

function on_toggle_history()
    if #history == 0 then
        return
    end
    if history_open then
        close_history_sheet()
    else
        history_open = true
        ui_remove_class("history-sheet", "hidden")
        ui_add_class("btn-history", "active")
        if selected_hist_idx < 1 or selected_hist_idx > #history then
            selected_hist_idx = 1
        end
        render_history()
    end
end

function on_history_select(row_idx, row_id)
    if type(row_idx) == "number" then
        local idx = row_idx + 1
        if idx >= 1 and idx <= #history then
            selected_hist_idx = idx
            return
        end
    end
    if type(row_id) == "string" then
        local found = find_history_idx_by_id(row_id)
        if found ~= nil then
            selected_hist_idx = found
        end
    end
end

function on_history_dblclick(row_id)
    local found = find_history_idx_by_id(row_id)
    if found ~= nil then
        selected_hist_idx = found
    end
    on_history_insert()
end

function on_hist_mode_expr(checked)
    if checked then
        history_mode = "expr"
    end
end

function on_hist_mode_res(checked)
    if checked then
        history_mode = "result"
    end
end

function on_history_insert()
    if #history == 0 then
        close_history_sheet()
        return
    end
    local idx = selected_hist_idx
    if idx < 1 or idx > #history then
        idx = 1
    end
    local item = history[idx]
    local chosen = (history_mode == "expr") and item.expr or item.result
    close_history_sheet()
    insert_token(chosen)
end

function on_history_close()
    close_history_sheet()
end

function on_history_clear()
    history = {}
    selected_hist_idx = 0
    ui_clear("history-list")
    sync_history_buttons()
    close_history_sheet()
end

function on_undo()
    if #history == 0 then
        return
    end
    local item = table.remove(history, 1)
    hide_error()
    expr_value = item.expr
    ui_set_value("expr-entry", expr_value)
    sync_history_buttons()
    if history_open then
        if #history == 0 then
            close_history_sheet()
        else
            selected_hist_idx = 1
            render_history()
        end
    end
    ui_focus("expr-entry")
    update_base_strip(nil)
end

-- ---- Basic Keypad Callbacks ----

function on_key_0()   insert_token("0") end
function on_key_1()   insert_token("1") end
function on_key_2()   insert_token("2") end
function on_key_3()   insert_token("3") end
function on_key_4()   insert_token("4") end
function on_key_5()   insert_token("5") end
function on_key_6()   insert_token("6") end
function on_key_7()   insert_token("7") end
function on_key_8()   insert_token("8") end
function on_key_9()   insert_token("9") end
function on_key_dot() insert_token(decimal_symbol) end
function on_key_pct() insert_token("%") end
function on_key_div() insert_token(SYM_DIV) end
function on_key_mul() insert_token(SYM_MUL) end
function on_key_sub() insert_token("-") end
function on_key_add() insert_token("+") end

function on_key_ans()
    if #history == 0 then
        ui_focus("expr-entry")
        return
    end
    insert_token(history[1].result)
end

-- ---- Extended Keypad Callbacks ----

function on_key_lparen() insert_token("(") end
function on_key_rparen() insert_token(")") end
function on_key_pow()    insert_token("^") end
function on_key_pi()     insert_token(SYM_PI) end
function on_key_e()      insert_token("e") end

function on_fn_log10() wrap_function("log") end
function on_fn_ln()    wrap_function("ln") end
function on_fn_sqrt()  wrap_function(SYM_SQRT) end
function on_fn_sin()   wrap_function("sin") end
function on_fn_sinh()  wrap_function("sinh") end
function on_fn_asin()  wrap_function("asin") end
function on_fn_cos()   wrap_function("cos") end
function on_fn_cosh()  wrap_function("cosh") end
function on_fn_acos()  wrap_function("acos") end
function on_fn_tan()   wrap_function("tan") end
function on_fn_tanh()  wrap_function("tanh") end
function on_fn_atan()  wrap_function("atan") end

function on_fn_reciprocal()
    if trim_spaces(expr_value) == "" then
        ui_focus("expr-entry")
        return
    end
    hide_error()
    expr_value = "1/(" .. expr_value .. ")"
    ui_set_value("expr-entry", expr_value)
    on_equals()
end

-- ---- Memory Register & Grand Total Callbacks ----

function on_mem_store()
    if trim_spaces(expr_value) == "" then
        ui_focus("expr-entry")
        return
    end
    local val, _, err = evaluate_expression(expr_value)
    if err ~= nil then
        show_error(err)
        ui_focus("expr-entry")
        return
    end
    hide_error()
    memory_val = val
    has_memory = true
    ui_set_disabled("btn-mr", false)
    ui_set_disabled("btn-mc", false)
    ui_focus("expr-entry")
end

function on_mem_recall()
    if not has_memory then
        ui_focus("expr-entry")
        return
    end
    local formatted = format_number(memory_val)
    if formatted ~= nil then
        insert_token(formatted)
    else
        ui_focus("expr-entry")
    end
end

function on_mem_add()
    if trim_spaces(expr_value) == "" then
        ui_focus("expr-entry")
        return
    end
    local val, _, err = evaluate_expression(expr_value)
    if err ~= nil then
        show_error(err)
        ui_focus("expr-entry")
        return
    end
    local next_mem, cerr = clamp_eps(memory_val + val)
    if cerr ~= nil then
        show_error(cerr)
        ui_focus("expr-entry")
        return
    end
    hide_error()
    memory_val = next_mem
    has_memory = true
    ui_set_disabled("btn-mr", false)
    ui_set_disabled("btn-mc", false)
    ui_focus("expr-entry")
end

function on_mem_sub()
    if trim_spaces(expr_value) == "" then
        ui_focus("expr-entry")
        return
    end
    local val, _, err = evaluate_expression(expr_value)
    if err ~= nil then
        show_error(err)
        ui_focus("expr-entry")
        return
    end
    local next_mem, cerr = clamp_eps(memory_val - val)
    if cerr ~= nil then
        show_error(cerr)
        ui_focus("expr-entry")
        return
    end
    hide_error()
    memory_val = next_mem
    has_memory = true
    ui_set_disabled("btn-mr", false)
    ui_set_disabled("btn-mc", false)
    ui_focus("expr-entry")
end

function on_mem_clear()
    memory_val = 0.0
    has_memory = false
    ui_set_disabled("btn-mr", true)
    ui_set_disabled("btn-mc", true)
    ui_focus("expr-entry")
end

function on_grand_total()
    if #history == 0 then
        ui_focus("expr-entry")
        return
    end
    hide_error()
    local total = 0.0
    for i = 1, #history do
        total = total + history[i].value
    end
    local clamped, cerr = clamp_eps(total)
    if cerr ~= nil then
        show_error(cerr)
        ui_focus("expr-entry")
        return
    end
    local formatted = format_number(clamped)
    if formatted == nil then
        show_error("Result is too large.")
        ui_focus("expr-entry")
        return
    end
    expr_value = formatted
    ui_set_value("expr-entry", expr_value)
    ui_focus("expr-entry")
    update_base_strip(clamped)
end

-- ---- Keyboard Accelerator Handler (Window-Wide + Unfocused Fallback) ----

function on_key(key, mods)
    local m = mods or 0
    local shift = (m % 2) == 1
    local ctrl  = (math.floor(m / 4) % 2) == 1
    local alt   = (math.floor(m / 8) % 2) == 1

    if ctrl and not alt then
        if key == "q" then
            ui_close()
            return
        elseif key == "e" then
            on_toggle_extended()
            return
        elseif key == "h" then
            on_toggle_history()
            return
        elseif key == "z" then
            on_undo()
            return
        elseif key == "c" then
            if expr_value ~= "" then
                ui_clipboard_copy(expr_value)
            end
            return
        elseif key == "v" then
            ui_focus("expr-entry")
            ui_clipboard_paste()
            return
        end
    end

    if key == "escape" then
        if history_open then
            close_history_sheet()
        else
            on_clear()
        end
        return
    end

    if history_open or ctrl or alt then
        return
    end

    -- Fallback when expression entry is not currently focused
    if shift then
        if key == "=" then
            insert_token("+")
        elseif key == "8" then
            insert_token(SYM_MUL)
        elseif key == "5" then
            insert_token("%")
        elseif key == "6" then
            insert_token("^")
        elseif key == "9" then
            insert_token("(")
        elseif key == "0" then
            insert_token(")")
        end
        return
    end

    if string.len(key) == 1 and key >= "0" and key <= "9" then
        insert_token(key)
    elseif key == "." then
        insert_token(decimal_symbol)
    elseif key == "+" or key == "-" or key == "(" or key == ")" or key == "^" or key == "%" then
        insert_token(key)
    elseif key == "*" then
        insert_token(SYM_MUL)
    elseif key == "/" then
        insert_token(SYM_DIV)
    elseif key == "enter" or key == "=" then
        on_equals()
    elseif key == "backspace" or key == "delete" then
        on_backspace()
    end
end

-- Sync initial system theme at startup so #error-bar styles cleanly in Dark mode
local init_info = ui_sys_info()
if init_info ~= nil and init_info.theme ~= nil then
    on_appearance_changed(init_info.theme, init_info.accent, init_info.scale_q16)
end

-- Auto-focus expression entry at startup
ui_focus("expr-entry")
