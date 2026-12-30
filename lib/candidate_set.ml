type 'c entry = { id : string; value : 'c }
type 'c t = 'c entry list

let of_entries entries =
  let seen = Hashtbl.create 16 in
  let rec go = function
    | [] -> Ok entries
    | e :: rest ->
        if Hashtbl.mem seen e.id then Error (Error.Duplicate_id e.id)
        else (
          Hashtbl.add seen e.id ();
          go rest)
  in
  go entries

let of_list ~id values =
  of_entries (List.map (fun v -> { id = id v; value = v }) values)

let empty = []
let entries t = t
let ids t = List.map (fun e -> e.id) t
let length = List.length

let filter p t =
  let rec go acc = function
    | [] -> Ok (List.rev acc)
    | e :: rest -> (
        match p e with
        | Error err -> Error err
        | Ok true -> go (e :: acc) rest
        | Ok false -> go acc rest)
  in
  go [] t
