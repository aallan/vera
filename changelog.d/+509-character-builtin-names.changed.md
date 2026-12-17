- **The string classifiers test every character and follow the naming rule, and `string_capitalize` replaces the first-character case functions** (part of [#509](https://github.com/aallan/vera/issues/509)).  `is_digit`, `is_alpha`, `is_alphanumeric`, `is_whitespace`, `is_upper` and `is_lower` looked at the first byte of a string alone, so `is_digit("1abc")` was `true`, and their names broke the `domain_is_predicate` rule of spec §9.1.1.  They are now `string_is_digit`, `string_is_alpha`, `string_is_alphanumeric`, `string_is_whitespace`, `string_is_upper` and `string_is_lower`, true when the string is non-empty and every character is in the class (Python's `str.isdigit` and its siblings).  `string_is_upper` is true when the string has an upper-case letter and no lower-case one, so `string_is_upper("A1")` is `true`, and `string_is_lower` is its mirror.  `char_to_upper` and `char_to_lower` are replaced by one function, `string_capitalize`, after Python's `str.capitalize`: the first character upper-cased and the rest lower-cased.  `to_string` was a second spelling of `int_to_string` and is gone.  The classes are still ASCII.  The seven are library functions written in Vera (`vera/library/string.vera`), so no host and no inline translator implements them, and spec §9.1.1 now lists every domain and every prefix-less name, and says that built-in names use American spelling.
  - **Upgrade note:** the old names are removed with no alias, and a call of one is an unresolved function (`E200`).  Rename each call:
    | Old | New |
    |-----|-----|
    | `is_digit(s)` | `string_is_digit(s)` |
    | `is_alpha(s)` | `string_is_alpha(s)` |
    | `is_alphanumeric(s)` | `string_is_alphanumeric(s)` |
    | `is_whitespace(s)` | `string_is_whitespace(s)` |
    | `is_upper(s)` | `string_is_upper(s)` |
    | `is_lower(s)` | `string_is_lower(s)` |
    | `char_to_upper(s)` | `string_capitalize(s)` |
    | `char_to_lower(s)` | none |
    | `to_string(n)` | `int_to_string(n)` |
  - **Upgrade note:** a classifier now asks about every character, not the first: `is_digit("1abc")` was `true` and `string_is_digit("1abc")` is `false`.  A program that classified one character passes a one-character string and gets the answer it had.  `char_to_upper(s)` left the rest of the string as it was, and `string_capitalize(s)` lower-cases it: `char_to_upper("aBC")` was `"ABC"`, and `string_capitalize("aBC")` is `"Abc"`.  `char_to_lower` has no successor: write `string_concat(string_lower(string_slice(s, 0, 1)), string_slice(s, 1, string_length(s)))` for a non-empty `s`.
