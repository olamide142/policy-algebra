#!/bin/sh
# Usage: run.sh OCAMLC LIBRARY_CMI CASE.ml...
# LIBRARY_CMI is the library's main compiled interface; its directory holds
# every module's interface.
# Type-checks each case against the installed library. ok_*.ml must compile;
# every other case must fail with the message in its "(* expect: ... *)" line.
ocamlc=$1; inc=$(dirname "$2"); shift 2
here=$(dirname "$0")
status=0
for case in "$@"; do
  name=$(basename "$case")
  case "$name" in *.ml) ;; *) continue ;; esac
  tmp=$(mktemp -d)
  cat "$here/prelude.ml.inc" "$case" > "$tmp/$name"
  if "$ocamlc" -I "$inc" -stop-after typing -c -o "$tmp/out" "$tmp/$name" > "$tmp/log" 2>&1; then
    compiled=yes
  else
    compiled=no
  fi
  expect=$(sed -n 's/^(\* expect: \(.*\) \*)$/\1/p' "$case" | head -1)
  case "$name" in
    ok_*)
      if [ $compiled = yes ]; then echo "ok    $name compiles"
      else echo "FAIL  $name should compile:"; cat "$tmp/log"; status=1; fi ;;
    *)
      if [ -z "$expect" ]; then echo "FAIL  $name has no (* expect: ... *) line"; status=1
      elif [ $compiled = no ] && grep -qF "$expect" "$tmp/log"; then echo "ok    $name rejected ($expect)"
      else echo "FAIL  $name should be rejected with: $expect"; cat "$tmp/log"; status=1; fi ;;
  esac
  rm -rf "$tmp"
done
exit $status
