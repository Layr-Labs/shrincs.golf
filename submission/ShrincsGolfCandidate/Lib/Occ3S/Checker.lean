/-!
# `Lib.Occ3S.Checker` — packed-literal decoding + witness checking (kernel side)

Tables are shipped as ONE `Nat` literal per table (word width `w` bits, little-endian word stream)
instead of nested `List` literals, so the `.olean` stores a single GMP integer per table.
Layout (mirrors `tools/gen_occ_certs.py`): `Nat` = 1 word, `List T` = length word ++ items,
pair = fst ++ snd.  All decoders are structurally recursive (no fuel, no `let`).
-/

namespace ShrincsGolfCandidate.Lib.Occ3S.Pack

/-- Word `i` of the stream `n` with word width `w`. -/
def wd (w n i : Nat) : Nat := (n >>> (w * i)) % 2 ^ w

/-- `k` consecutive items read with `p`, starting at word index `i`; returns the next index. -/
def pReps {α : Type} (p : Nat → Nat → Nat → α × Nat) (w n : Nat) : Nat → Nat → List α × Nat
  | 0, i => ([], i)
  | k + 1, i =>
    match p w n i with
    | (a, j) =>
      match pReps p w n k j with
      | (l, j') => (a :: l, j')

def pN (w n i : Nat) : Nat × Nat := (wd w n i, i + 1)

def pL {α : Type} (p : Nat → Nat → Nat → α × Nat) (w n i : Nat) : List α × Nat :=
  pReps p w n (wd w n i) (i + 1)

def pP {α β : Type} (p : Nat → Nat → Nat → α × Nat) (q : Nat → Nat → Nat → β × Nat)
    (w n i : Nat) : (α × β) × Nat :=
  match p w n i with
  | (a, j) =>
    match q w n j with
    | (b, j') => ((a, b), j')

def pLN (w n : Nat) : List Nat := (pL pN w n 0).1
def pLLN (w n : Nat) : List (List Nat) := (pL (pL pN) w n 0).1
def pLNxN (w n : Nat) : List Nat × Nat := (pP (pL pN) pN w n 0).1
def pLLNxN (w n : Nat) : List (List Nat × Nat) := (pL (pP (pL pN) pN) w n 0).1

/-- Record `{q, mc, n1c, p64, tail64, matM, vecT, gLeaf}`-shaped table, built with constructor `mk`. -/
def pCtx {β : Type}
    (mk : Nat → Nat → Nat → List Nat → Nat → List (List Nat) → List Nat → List Nat → β)
    (w n : Nat) : β :=
  match pN w n 0 with
  | (q, i1) =>
  match pN w n i1 with
  | (mc, i2) =>
  match pN w n i2 with
  | (n1c, i3) =>
  match pL pN w n i3 with
  | (p64, i4) =>
  match pN w n i4 with
  | (t64, i5) =>
  match pL (pL pN) w n i5 with
  | (mM, i6) =>
  match pL pN w n i6 with
  | (vT, i7) =>
  match pL pN w n i7 with
  | (gL, _) => mk q mc n1c p64 t64 mM vT gL

end ShrincsGolfCandidate.Lib.Occ3S.Pack
