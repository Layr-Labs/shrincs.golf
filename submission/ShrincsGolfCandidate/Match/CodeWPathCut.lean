import ShrincsGolfCandidate.Match.CodeWBig
import ShrincsGolfCandidate.Match.CodeWTP
import ShrincsGolfCandidate.S2795.PathOC
/-! # Rounds 1 and 0 of the path tables in two kernel checks (`CodeWPathCut.lean`)

The local law of a round is stored as numerals (`lw4%`) and checked in its own file, so that a large load needs less memory at a time. -/
set_option exponentiation.threshold 100000
namespace PWE
open P512E
open ShrincsGolfCandidate.M167_2832.SplitFast (force force_eq force1_eq force2_eq mp)
open P512S (force3_eq)
open ShrincsGolfCandidate.M167_2832.SplitRun (force3)
noncomputable def eq4 : List (List (List (List ℕ))) → List (List (List (List ℕ))) → Bool := al2 eq3
/- The law of `lw1` (`k = 0`) and `lw0` (`k = 1`) in code that compiles well. Nothing is proved about it: the checks read only the numerals. -/
def lwT (k m W Pw q : Nat) (OP ON : List (List (List Nat))) : List (List (List (List Nat))) := Id.run do
  let (N, tE, tR, CP, CN) := if k = 0 then (167, 1, 14, CP1, CN1) else (173, 3, 12, CP0, CN0)
  let z := 16 * W
  let R := (Array.range 9).map fun a => let d := N ^ (m + a); (2 ^ Pw + d - 1) / d
  let C := (Array.range (q + 1)).map fun n => (Array.range (q + 1)).map fun j => Nat.choose n j
  let bs := (List.range ((tE + 1) * (tR + 1))).map fun i => ((tE - i / (tR + 1)) <<< z) + (tR - i % (tR + 1))
  let dot := fun (a b : List Nat) => (List.zipWith (· * ·) a b).sum
  let G := (Array.range (q + 1)).map fun n => let w := bs.map (· ^ n); List.zipWith (fun a b => dot a w - dot b w) CP CN
  let T := fun (O : List (List (List Nat))) => O.toArray.map fun r => r.toArray.map fun o => G.map (dot o)
  let P := T OP
  let Q := T ON
  let kR := fun (P : Array (Array (Array Nat))) (a b x : Nat) => ((List.range (a + 1)).map fun v => if v ≤ x ∧ x - v ≤ b then (C[b]!)[x - v]! * ((P[v]!)[a - v]!)[b - (x - v)]! else 0).sum
  let L := (Array.range (q + 1)).map fun s => (Array.range (min s 8 + 1)).map fun a => (Array.range (s + 1)).map fun x =>
    if a ≤ 7 then (if a + x = 0 then 0 else (kR P a (s - a) x - kR Q a (s - a) x) * R[a]!) else ((C[s]!)[x]! * ((tE <<< z) + tR) ^ (s - x)) <<< (15 * W + Pw)
  let sh := Pw - 32 + (if k = 0 then 0 else q)
  let o := (2 ^ (W * (16 * (q + 1))) - 1) / (2 ^ W - 1)
  let rn := o * (2 ^ sh - 1)
  let ms := o * (2 ^ (W - sh) - 1)
  let spl := fun (n a : Nat) => let a := ((a + rn) >>> sh) &&& ms; (List.range n).map fun e => (a >>> (z * e)) % 2 ^ z
  return (List.range (q + 1)).map fun s => if k = 0 then (L[s]!.map fun r => (List.range (s + 1)).map fun x => spl (s + 1 - x) r[x]!).toList
    else [(List.range (s + 1)).map fun x => spl (s + 1 - x) (((L[s]!)[min s 8]!)[x]! <<< q),
      (List.range (s + 1)).map fun x => spl (s + 1 - x) (((List.range (min s 8 + 1)).map fun a => ((L[s]!)[a]!)[x]! * (if a ≤ 7 then (C[s]!)[a]! else ((List.range (s - 7)).map fun j => (C[s]!)[8 + j]!).sum)).sum <<< (q - s))]
open Lean Elab Term Meta in
partial def rdT {α : Type} (f : Expr → MetaM α) (e : Expr) : MetaM (List α) := do
  let w ← ofExceptKernelException (Kernel.whnf (← getEnv) {} e)
  match w.getAppFnArgs with
  | (``List.cons, #[_, a, l]) => return (← f a) :: (← rdT f l)
  | _ => return []
end PWE
open Lean Elab Term in
/-- `lw4% k m W Pw q P N`: the law as numerals. -/
elab "lw4%" k:num m:num W:num Pw:num q:num P:ident N:ident : term => do
  let rd := fun (i : Ident) => do PWE.rdT (PWE.rdT (PWE.rdT fun e => do
    match ← ofExceptKernelException (Kernel.whnf (← getEnv) {} e) with | .lit (.natVal n) => return n | _ => return 0)) (Lean.mkConst (← realizeGlobalConstNoOverload i))
  let K := PWE.lwT k.getNat m.getNat W.getNat Pw.getNat q.getNat (← rd P) (← rd N)
  let nat := Lean.mkConst ``Nat
  let l1 := P512E.ltE nat; let l2 := P512E.ltE l1
  return P512E.lsE (P512E.ltE l2) <| K.map fun A => P512E.lsE l2 <| A.map fun r => P512E.lsE l1 <| r.map fun x => P512E.lsE nat <| x.map mkRawNatLit
open Lean Elab Term in
/-- `ck3W% q w e`: `ck3%` of `S2795/PathCk.lean`, with every numeral in pieces (`big`). -/
elab "ck3W%" q:num w:num e:term : term => do
  let e ← instantiateMVars (← elabTermEnsuringType e (Lean.mkConst ``Nat))
  let .ok (.lit (.natVal N)) := Kernel.whnf (← getEnv) {} e | throwError "no numeral"
  let (q, w) := (q.getNat, w.getNat); let m := q + 1
  let nat := Lean.mkConst ``Nat; let l1 := P512E.ltE nat
  return P512E.lsE (P512E.ltE l1) <| (List.range (min q 8 + 1)).map fun c => let n := (N >>> (w * m * m * c)) % 2 ^ (w * m * m)
    P512E.lsE l1 <| (List.range (q - c + 1)).map fun b => let r := (n >>> (w * m * b)) % 2 ^ (w * m)
      P512E.lsE nat <| (List.range (q - c - b + 1)).map fun i => MeanWGen.big ((r >>> (w * i)) % 2 ^ w)
namespace PWE
open P512E
open ShrincsGolfCandidate.M167_2832.SplitFast (force force_eq force1_eq force2_eq mp)
open P512S (force3_eq)
open ShrincsGolfCandidate.M167_2832.SplitRun (force3)
theorem eq4_ok {K C : List (List (List (List ℕ)))} (h : eq4 K C = true) : K = C := by
  have := al2_eq (g := id) (fun a b h => eq3_ok h) K C h
  rwa [List.map_id] at this
theorem lw1_ex (m W Pw q : ℕ) (P N : List (List (List ℕ))) : ∃ K, ∀ k, lw1 m W Pw q P N k = k K := by
  unfold lw1 lawE cst
  simp only [force_eq, force1_eq, force2_eq, force3_eq, force4_eq]
  exact ⟨_, fun _ => rfl⟩
theorem lw0_ex (m W Pw q : ℕ) (P N : List (List (List ℕ))) : ∃ K, ∀ k, lw0 m W Pw q P N k = k K := by
  unfold lw0 lawE cst
  simp only [force_eq, force1_eq, force2_eq, force3_eq, force4_eq]
  exact ⟨_, fun _ => rfl⟩
/-- Round 1 with the law `K`. -/
noncomputable def rk1 (p W J q : ℕ) (K : List (List (List (List ℕ)))) (V : List (List (List ℕ))) (k : List (List (List ℕ)) → ℕ) : ℕ :=
  rdE p W J (Nat.add (Nat.mul 4 q) 32) fun rd => rndE rd q 14 2 14 1 K V fun R => force3 (arr q R) k
/-- Round 0 with the law `K`. -/
noncomputable def rk0 (p W J q : ℕ) (K : List (List (List (List ℕ)))) (V : List (List (List ℕ))) (k : List (List (List ℕ)) → ℕ) : ℕ :=
  rdE p W J (Nat.add (Nat.mul 4 q) 32) fun rd => rndE rd q 12 4 12 3 K V k
theorem run1_cut {p W Pw J q : ℕ} {P N V : List (List (List ℕ))} {K : List (List (List (List ℕ)))} {k : List (List (List ℕ)) → ℕ} (h : lw1 (Nat.succ p) W Pw q P N (fun L => bN (eq4 L K)) = 1) (c : rk1 p W J q K V k = 1) :
    run1 p W Pw J q P N V k = 1 := by
  obtain ⟨L, e⟩ := lw1_ex (Nat.succ p) W Pw q P N
  rw [e] at h
  obtain rfl := eq4_ok (bN_ok h)
  unfold run1; simp only [e]; exact c
theorem run0_cut {p W Pw J q : ℕ} {P N V : List (List (List ℕ))} {K : List (List (List (List ℕ)))} {k : List (List (List ℕ)) → ℕ} (h : lw0 (Nat.succ p) W Pw q P N (fun L => bN (eq4 L K)) = 1) (c : rk0 p W J q K V k = 1) :
    run0 p W Pw J q P N V k = 1 := by
  obtain ⟨L, e⟩ := lw0_ex (Nat.succ p) W Pw q P N
  rw [e] at h
  obtain rfl := eq4_ok (bN_ok h)
  unfold run0; simp only [e]; exact c
end PWE
