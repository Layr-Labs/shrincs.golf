-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairKCut
set_option Elab.async false
set_option maxHeartbeats 1500000
namespace P512K.Product9
open P512G P512S
set_option exponentiation.threshold 100000

-- Keep only one or two of the three product tables live in a single reduction.
def tabulate (q C : ℕ) (P : P512K.T3) (e : CeN) (k : T2 → P512K.T3 → Bool) : Bool :=
  fN (2 *. e.b +. 2 *. e.h +. e.o) fun m =>
  fLL (w2 q m e.cc) fun w =>
  fL3 (cond (Nat.beq C 0) (vT0 320 e.b e.h m q P) (vT 320 e.b e.h m q P)) fun V =>
  bd3 (2 ^. 72) V &. k w V

def first (q go : ℕ) (S : St) (L : Ls0) (o : Out) (a : ℕ) :=
  tabulate q 28 o.PH (mkC go 1 (go -. 1) (6 *. go -. 2) 0) fun w V =>
    Nat.beq (rs (96 +. 2 *. S.eY) XS (pS q 28 w V L.SH)) a

def paired (q go : ℕ) (S : St) (o : Out) (Gs : List (ℕ × Lg0 × ℕ)) (k : ℕ → List ℕ → Bool) (a : ℕ) :=
  tabulate q 28 o.PH (mkC go 2 (go -. 2) (6 *. go -. 4) 0) fun wP VP =>
  tabulate q 28 o.PH (mkC go 2 (go -. 1) (6 *. go -. 6) 0) fun wQ VQ =>
    fN a fun a => fL (mp (fun G => rs (168 +. 2 *. S.eY) XS
      ((go -. 1) *. an (fun x => x.1 *. pP q 28 wP VP x.2) G.1 0 +.
        go *. an (fun x => x.1 *. pP q 28 wQ VQ x.2) G.2 0))
      (mp (fun G => (G.2.1.PPH, G.2.1.PQH)) Gs)) fun vs => k a vs

def groups (q go : ℕ) (S : St) (o : Out) (Gs : List (ℕ × Lg0 × ℕ)) (a b : ℕ) :=
  paired q go S o Gs (e1 a b) a

theorem bind {q C : ℕ} {P : P512K.T3} {e : CeN} {a : ℕ}
    (f : T2 → P512K.T3 → ℕ) (k : ℕ → Bool)
    (hs : tabulate q C P e (fun w V => Nat.beq (f w V) a) = true) (hg : k a = true) :
    tabulate q C P e (fun w V => k (f w V)) = true := by
  simp only [tabulate, fN_eq, fLL_eq, fL3_eq] at hs ⊢
  obtain ⟨hb, ha⟩ := cut_and hs
  apply cut_mk hb
  rwa [Nat.eq_of_beq_eq_true ha]

theorem join {q go : ℕ} {S : St} {L : Ls0} {o : Out} {Gs : List (ℕ × Lg0 × ℕ)} {a b : ℕ}
    (hs : first q go S L o a = true) (hg : groups q go S o Gs a b = true) :
    p5 q go S L o Gs (e1 a b) = true := by
  exact bind (q := q) (C := 28) (P := o.PH) (e := mkC go 1 (go -. 1) (6 *. go -. 2) 0)
    (a := a) (fun w V => rs (96 +. 2 *. S.eY) XS (pS q 28 w V L.SH))
    (paired q go S o Gs (e1 a b)) hs hg
end P512K.Product9
