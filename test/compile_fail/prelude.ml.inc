open Policy_algebra

let n =
  Feature.candidate ~namespace:"cf" ~name:"n" ~ty:Value.Int ~measure:Unitless
    (fun () (x : int) -> Some (Int64.of_int x))

let flag =
  Feature.candidate ~namespace:"cf" ~name:"flag" ~ty:Value.Bool
    ~measure:Unitless (fun () (x : int) -> Some (x > 0))
