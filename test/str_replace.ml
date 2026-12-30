(* Rename the identity tokens in a rendered result such as "J3, J2; used 5". *)
let map_tokens f s =
  let buf = Buffer.create (String.length s) in
  let tok = Buffer.create 8 in
  let flush () =
    if Buffer.length tok > 0 then (
      Buffer.add_string buf (f (Buffer.contents tok));
      Buffer.clear tok)
  in
  String.iter
    (fun ch ->
      match ch with
      | 'A' .. 'Z' | 'a' .. 'z' | '0' .. '9' | '_' -> Buffer.add_char tok ch
      | _ ->
          flush ();
          Buffer.add_char buf ch)
    s;
  flush ();
  Buffer.contents buf
