import ShrincsGolfCandidate.Match.CodeWMid
import ShrincsGolfCandidate.Match.CodeWS2
import ShrincsGolfCandidate.S2795.PairCk
import ShrincsGolfCandidate.S2795.PairKStA
/-!
# Round-13-stripped own-table (`O_no13`) — Part A (theory, elaborators, loads 13..22) (`CodeWSMod.lean`)
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
set_option Elab.async false

namespace PWS
open PDW PWL
open P512S (T3 St Par rl mR tabQ tabN_nn OwnOK InvP lqI cond_ne dom_le)
open PD0 (domC)

/-- Zero 3D table of load-`q` shape. -/
def zero3 (q : ℕ) : T3 :=
  rl (min q 8 + 1) fun c => rl (q - c + 1) fun b => rl (q - c - b + 1) fun _ => 0

/-- Kernel check for one `O_no13` middle-round step, reusing `S'.W, S'.X, S'.f1, S'.f2` and `P`. -/
noncomputable def bM_O (q : ℕ) (KT TS : T3) (K2 : List (List ℕ)) (S' _S : St) (P : Par) (O' O : T3) : Bool :=
  PD0.fn P.cV fun cV => PD0.fn P.tV fun tV => PD0.fn P.cO fun cO => PD0.fn P.tO fun tO =>
  Nat.beq (mR q P.z cV tV cO tO KT TS K2 S'.f1 S'.f2 S'.W S'.X (zero3 q) O' (fun _ Onew => cond (domC q Onew O) 1 0)) 1

/-- Same-owner middle-round pair value dropping round 13 (`n = 1` is `0`). -/
noncomputable def valO_no13 {I : Type} [Fintype I] [DecidableEq I]
    (Φ : (I → P512S.Owner) → P512S.Owner → P512S.Owner → ℚ) : ℕ → (I → P512S.Owner) → P512S.Owner → ℚ
  | 0, _, _ => 0
  | 1, _, _ => 0
  | n + 2, p, t => PWS.ownRound (valP Φ P512L.lastO (n + 1)).1 (valO_no13 Φ (n + 1)) p t

/-- One step of `O_no13` soundness directly from `mR_sound` and existing `ChkL`. -/
theorem own_no13_step {I : Type} [Fintype I] [DecidableEq I] {q : ℕ} (hq : q ≤ 28) (hI : Fintype.card I = q)
    {S' S : St} {P : Par} (c : ChkL q S' S P)
    {Φ : (I → P512S.Owner) → P512S.Owner → P512S.Owner → ℚ} {Ψ_old Ψ : (I → P512S.Owner) → P512S.Owner → ℚ}
    (h : InvP q KT S' Φ Ψ_old) {O' O : T3}
    (hO : OwnOK Ψ (tabQ O' S'.eO))
    (hM : bM_O q KT MM.TS MM.K2g S' S P O' O = true) :
    OwnOK (PWS.ownRound Φ Ψ) (tabQ O S.eO) := by
  obtain ⟨-, ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩, -, -⟩ := c.sc
  have ne : ∀ {n : ℕ}, Nat.beq n 1 = true → n ≠ 0 := fun h => by rw [Nat.eq_of_beq_eq_true h]; exact one_ne_zero
  unfold bM_O at hM
  simp only [PD0.fn_eq] at hM
  have L := loc hq
  obtain ⟨_, Onew, e1, M⟩ := PWS.mR_sound hq hq L.kt L.mt L.l2 L.lT b9 b10 b1 b2 b3 b4 b5 b6 b7 b8 (ne hM)
  have r1 := ne hM
  rw [e1] at r1
  obtain ⟨dO, -⟩ := cond_ne r1
  obtain ⟨-, M2⟩ := M hI Φ h.dM
  exact fun p t => (M2 Ψ hO p t).trans (dom_le dO _ (lqI hI p t))

/-- Full 11-round soundness for `O_no13` at load `q`. -/
theorem mid2_no13 {q : ℕ} (hq : q ≤ 28) {S : ℕ → St} {P : ℕ → Par} {O : ℕ → T3}
    (hs : PWL.startC q (S 12) = true) (c : ∀ r < 12, ChkL q (S (r + 1)) (S r) (P r))
    (hO : ∀ r < 11, bM_O q KT MM.TS MM.K2g (S (r + 1)) (S r) (P r) (O (r + 1)) (O r) = true) :
    ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = q →
      OwnOK (valO_no13 (I := I) PWL.lastP 12) (tabQ (O 0) (S 0).eO) := by
  intro I _ _ hI
  have hInv : ∀ n ≤ 12, InvP q KT (S (12 - n)) (I := I) (valP PWL.lastP P512L.lastO n).1 (valP PWL.lastP P512L.lastO n).2 := by
    intro n
    induction n with
    | zero => exact fun _ => PWL.start_ok le_rfl hq hs KT hI
    | succ n ih =>
      intro hn
      have hr := c (12 - (n + 1)) (by omega)
      rw [show 12 - (n + 1) + 1 = 12 - n by omega] at hr
      exact PWS.inv_step hq le_rfl (loc hq) hr hI (ih (by omega))
  have hOwn : ∀ n, 1 ≤ n → n ≤ 12 → OwnOK (valO_no13 (I := I) PWL.lastP n) (tabQ (O (12 - n)) (S (12 - n)).eO) := by
    intro n
    induction n with
    | zero => intro h1; omega
    | succ n ih =>
      intro _ hn
      rcases Nat.eq_zero_or_pos n with rfl | hn1
      · intro p t; exact tabN_nn _ _ _ _ _
      · have hr := c (12 - (n + 1)) (by omega)
        have hmr := hO (12 - (n + 1)) (by omega)
        rw [show 12 - (n + 1) + 1 = 12 - n by omega] at hr hmr
        have hstep := own_no13_step hq hI hr (hInv n (by omega)) (ih hn1 (by omega)) hmr
        cases n with
        | zero => omega
        | succ m => exact hstep
  exact hOwn 12 (by omega) le_rfl

end PWS

namespace P512K
open P512P P512S P512V P512G PD0 Lean Meta Elab PairCk

private def toArr2 (l : List (List ℕ)) : PairCk.T2 := (l.map List.toArray).toArray
private def toArr3 (l : List (List (List ℕ))) : PairCk.Tb := (l.map toArr2).toArray
private def toList3 (a : PairCk.Tb) : P512K.T3 := (a.map fun r => (r.map Array.toList).toList).toList

private def rdPar (env : Environment) (e : Expr) : MetaM (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := do
  let n := rdN env
  let z := mkApp (mkConst ``Par.z) e
  let aA ← n (mkApp (mkConst ``MSc.A) z)
  let aB ← n (mkApp (mkConst ``MSc.B) z)
  let d1 ← n (mkApp (mkConst ``MSc.d1) z)
  let d2 ← n (mkApp (mkConst ``MSc.d2) z)
  let c1 ← n (mkApp (mkConst ``MSc.c1) z)
  let c2 ← n (mkApp (mkConst ``MSc.c2) z)
  let cO ← n (mkApp (mkConst ``Par.cO) e)
  let tO ← n (mkApp (mkConst ``Par.tO) e)
  return (aA, aB, d1, d2, c1, c2, cO, tO)

private def stepO (q : Nat) (P1 : PairCk.Tb) (TS : PairCk.Tb) (K2 : PairCk.T2)
    (W X O : PairCk.Tb) (f1 f2 : PairCk.Fm) (aA aB d1 d2 c1 c2 cO tO : Nat) : PairCk.Tb := Id.run do
  let B := fun F => PairCk.bars q F 65536 40
  let fs := #[(f1, d1, c1), (f2, d2, c2)].map fun (f, d, c) =>
    (PairCk.ctr q P1 f d, PairCk.pws ((7 * f.e0 + f.e1) / 8 + 1) (q + 1) (2 ^ 24),
     PairCk.pws ((6 * (7 * f.e0 + f.e1) + 2 * (7 * f.e0 + f.be)) / 64 + 1) (q + 1) (2 ^ 24), c)
  let bW := B W
  let bX := B X
  let bO := B O
  let R : Array (Array Nat) := bW.mapIdx fun s R => R.mapIdx fun h U => Id.run do
    let o := q - s - h
    let Xh := (bX.getD s #[]).getD h #[]
    let mut D := 0
    for x in [0:s / 2 + 1] do
      let ts := (TS.getD s #[]).getD x #[]
      for z in [x:s - x + 1] do
        let mut v := ((U.getD x 0 * U.getD z 0) <<< aA) + ((Xh.getD x 0 * Xh.getD z 0) <<< aB)
        for (E, pu, po, c) in fs do
          v := v + (PairCk.at3 E h x (z - x) * pu.getD (s - x - z) 0 * po.getD o 0) <<< c
        D := D + ts.getD (z - x) 0 * v
    let k := K2.getD s #[]
    return D + (PairCk.dot k ((bO.getD s #[]).getD h #[]) <<< cO)
  return PairCk.build q fun c b h =>
    if PairCk.ce (c + b) < c then 0
    else PairCk.sl ((R.getD (c + b) #[]).getD h 0) 256 (PairCk.ce (c + b) - c) / 2 ^ tO + 1

private def toFm (f : FamL) : PairCk.Fm := ⟨toArr2 f.E, f.be, f.e1, f.e0, #[], #[], 0, 0⟩

/-- `genNo13 q`: generates `O10 .. O0` inside the current namespace from `PDW.R<q>.S1..S11, P0..P10`. -/
elab "genNo13 " q:num : command => do
  let ns ← getCurrNamespace
  Command.liftTermElabM do
    let q := q.getNat; let env ← getEnv
    let l1 := rdL (rdN env) env; let l2 := rdL l1 env; let l3 := rdL l2 env
    let KT := toArr3 (← l3 (mkConst ``PDW.KT))
    let TS := toArr3 (← l3 (mkConst ``PDW.MM.TS))
    let K2 := toArr2 (← l2 (mkConst ``PDW.MM.K2g))
    let P1r := PairCk.cnt q KT (PairCk.pws 65536 (q + 1) (2 ^ 24))
    let P1 : PairCk.Tb := P1r.mapIdx fun s r => (Array.range (PairCk.ce s + 1)).map fun c =>
      r.map fun v => PairCk.sl v 128 (3 * (PairCk.ce s - c))
    let rns := Name.mkSimple s!"R{q}"
    let mut Ocur := PairCk.build q fun _ _ _ => 0
    for idx in [0:11] do
      let r := 10 - idx
      let sName := `PDW ++ rns ++ Name.mkSimple s!"S{r + 1}"
      let pName := `PDW ++ rns ++ Name.mkSimple s!"P{r}"
      let S' ← rdSt env (mkConst sName)
      let (aA, aB, d1, d2, c1, c2, cO, tO) ← rdPar env (mkConst pName)
      Ocur := stepO q P1 TS K2 (toArr3 S'.W) (toArr3 S'.X) Ocur (toFm S'.f1) (toFm S'.f2) aA aB d1 d2 c1 c2 cO tO
      addL (ns ++ Name.mkSimple s!"O{r}") (toList3 Ocur)

/-- `rnd1WMod q s`: emit `VX, bX, VO, bO, MO, MT, U` for modified `S_mod`. -/
elab "rnd1WMod " q:num s:ident : command => do
  let ns ← getCurrNamespace
  Command.liftTermElabM do
    let q := q.getNat; let env ← getEnv
    let S ← rdSt env (mkConst s.getId)
    let K1 ← rdL (rdL (rdL (rdN env) env) env) env (mkConst ``PWK.K1r)
    let L : Lc := ⟨KOr, KVr, [(4, KHr4), (2, KHr2), (1, KHr1), (4, KHr12), (2, KHr10), (1, KHr9)],
      [(4, KDr4), (2, KDr2), (1, KDr1), (4, KDr12), (2, KDr10), (1, KDr9)], Jr, T14r, T8r, S14r, S8r, K1⟩
    let (T, _d, U) := gen1 q S L
    for (n, t) in T do
      if n == "VX" || n == "bX" || n == "VO" || n == "bO" || n == "MO" || n == "MT" then
        addL (ns ++ .mkSimple n) t
    addL (ns ++ `U) U

end P512K

namespace PWS
open PDW P512K
namespace M13
genNo13 13
theorem h10 : bM_O 13 KT MM.TS MM.K2g R13.S11 R13.S10 R13.P10 (zero3 13) O10 = true := by decide +kernel
theorem h9 : bM_O 13 KT MM.TS MM.K2g R13.S10 R13.S9 R13.P9 O10 O9 = true := by decide +kernel
theorem h8 : bM_O 13 KT MM.TS MM.K2g R13.S9 R13.S8 R13.P8 O9 O8 = true := by decide +kernel
theorem h7 : bM_O 13 KT MM.TS MM.K2g R13.S8 R13.S7 R13.P7 O8 O7 = true := by decide +kernel
theorem h6 : bM_O 13 KT MM.TS MM.K2g R13.S7 R13.S6 R13.P6 O7 O6 = true := by decide +kernel
theorem h5 : bM_O 13 KT MM.TS MM.K2g R13.S6 R13.S5 R13.P5 O6 O5 = true := by decide +kernel
theorem h4 : bM_O 13 KT MM.TS MM.K2g R13.S5 R13.S4 R13.P4 O5 O4 = true := by decide +kernel
theorem h3 : bM_O 13 KT MM.TS MM.K2g R13.S4 R13.S3 R13.P3 O4 O3 = true := by decide +kernel
theorem h2 : bM_O 13 KT MM.TS MM.K2g R13.S3 R13.S2 R13.P2 O3 O2 = true := by decide +kernel
theorem h1 : bM_O 13 KT MM.TS MM.K2g R13.S2 R13.S1 R13.P1 O2 O1 = true := by decide +kernel
theorem h0 : bM_O 13 KT MM.TS MM.K2g R13.S1 R13.S0 R13.P0 O1 O0 = true := by decide +kernel
theorem mid2_no13_13 : ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = 13 →
    P512S.OwnOK (valO_no13 (I := I) PWL.lastP 12) (P512S.tabQ O0 R13.S0.eO) :=
  mid2_no13 (q := 13) (by decide)
    (S := fun r => match r with | 0 => R13.S0 | 1 => R13.S1 | 2 => R13.S2 | 3 => R13.S3 | 4 => R13.S4 | 5 => R13.S5 | 6 => R13.S6 | 7 => R13.S7 | 8 => R13.S8 | 9 => R13.S9 | 10 => R13.S10 | 11 => R13.S11 | _ => R13.S12)
    (P := fun r => match r with | 0 => R13.P0 | 1 => R13.P1 | 2 => R13.P2 | 3 => R13.P3 | 4 => R13.P4 | 5 => R13.P5 | 6 => R13.P6 | 7 => R13.P7 | 8 => R13.P8 | 9 => R13.P9 | 10 => R13.P10 | _ => R13.P11)
    (O := fun r => match r with | 0 => O0 | 1 => O1 | 2 => O2 | 3 => O3 | 4 => O4 | 5 => O5 | 6 => O6 | 7 => O7 | 8 => O8 | 9 => O9 | 10 => O10 | _ => zero3 13)
    start13
    (fun r hr => by
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [R13.chk0, R13.chk1, R13.chk2, R13.chk3, R13.chk4, R13.chk5, R13.chk6, R13.chk7, R13.chk8, R13.chk9, R13.chk10, R13.chk11])
    (fun r hr => by
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10])
end M13

namespace M14
genNo13 14
theorem h10 : bM_O 14 KT MM.TS MM.K2g R14.S11 R14.S10 R14.P10 (zero3 14) O10 = true := by decide +kernel
theorem h9 : bM_O 14 KT MM.TS MM.K2g R14.S10 R14.S9 R14.P9 O10 O9 = true := by decide +kernel
theorem h8 : bM_O 14 KT MM.TS MM.K2g R14.S9 R14.S8 R14.P8 O9 O8 = true := by decide +kernel
theorem h7 : bM_O 14 KT MM.TS MM.K2g R14.S8 R14.S7 R14.P7 O8 O7 = true := by decide +kernel
theorem h6 : bM_O 14 KT MM.TS MM.K2g R14.S7 R14.S6 R14.P6 O7 O6 = true := by decide +kernel
theorem h5 : bM_O 14 KT MM.TS MM.K2g R14.S6 R14.S5 R14.P5 O6 O5 = true := by decide +kernel
theorem h4 : bM_O 14 KT MM.TS MM.K2g R14.S5 R14.S4 R14.P4 O5 O4 = true := by decide +kernel
theorem h3 : bM_O 14 KT MM.TS MM.K2g R14.S4 R14.S3 R14.P3 O4 O3 = true := by decide +kernel
theorem h2 : bM_O 14 KT MM.TS MM.K2g R14.S3 R14.S2 R14.P2 O3 O2 = true := by decide +kernel
theorem h1 : bM_O 14 KT MM.TS MM.K2g R14.S2 R14.S1 R14.P1 O2 O1 = true := by decide +kernel
theorem h0 : bM_O 14 KT MM.TS MM.K2g R14.S1 R14.S0 R14.P0 O1 O0 = true := by decide +kernel
theorem mid2_no13_14 : ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = 14 →
    P512S.OwnOK (valO_no13 (I := I) PWL.lastP 12) (P512S.tabQ O0 R14.S0.eO) :=
  mid2_no13 (q := 14) (by decide)
    (S := fun r => match r with | 0 => R14.S0 | 1 => R14.S1 | 2 => R14.S2 | 3 => R14.S3 | 4 => R14.S4 | 5 => R14.S5 | 6 => R14.S6 | 7 => R14.S7 | 8 => R14.S8 | 9 => R14.S9 | 10 => R14.S10 | 11 => R14.S11 | _ => R14.S12)
    (P := fun r => match r with | 0 => R14.P0 | 1 => R14.P1 | 2 => R14.P2 | 3 => R14.P3 | 4 => R14.P4 | 5 => R14.P5 | 6 => R14.P6 | 7 => R14.P7 | 8 => R14.P8 | 9 => R14.P9 | 10 => R14.P10 | _ => R14.P11)
    (O := fun r => match r with | 0 => O0 | 1 => O1 | 2 => O2 | 3 => O3 | 4 => O4 | 5 => O5 | 6 => O6 | 7 => O7 | 8 => O8 | 9 => O9 | 10 => O10 | _ => zero3 14)
    start14
    (fun r hr => by
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [R14.chk0, R14.chk1, R14.chk2, R14.chk3, R14.chk4, R14.chk5, R14.chk6, R14.chk7, R14.chk8, R14.chk9, R14.chk10, R14.chk11])
    (fun r hr => by
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10])
end M14

namespace M15
genNo13 15
theorem h10 : bM_O 15 KT MM.TS MM.K2g R15.S11 R15.S10 R15.P10 (zero3 15) O10 = true := by decide +kernel
theorem h9 : bM_O 15 KT MM.TS MM.K2g R15.S10 R15.S9 R15.P9 O10 O9 = true := by decide +kernel
theorem h8 : bM_O 15 KT MM.TS MM.K2g R15.S9 R15.S8 R15.P8 O9 O8 = true := by decide +kernel
theorem h7 : bM_O 15 KT MM.TS MM.K2g R15.S8 R15.S7 R15.P7 O8 O7 = true := by decide +kernel
theorem h6 : bM_O 15 KT MM.TS MM.K2g R15.S7 R15.S6 R15.P6 O7 O6 = true := by decide +kernel
theorem h5 : bM_O 15 KT MM.TS MM.K2g R15.S6 R15.S5 R15.P5 O6 O5 = true := by decide +kernel
theorem h4 : bM_O 15 KT MM.TS MM.K2g R15.S5 R15.S4 R15.P4 O5 O4 = true := by decide +kernel
theorem h3 : bM_O 15 KT MM.TS MM.K2g R15.S4 R15.S3 R15.P3 O4 O3 = true := by decide +kernel
theorem h2 : bM_O 15 KT MM.TS MM.K2g R15.S3 R15.S2 R15.P2 O3 O2 = true := by decide +kernel
theorem h1 : bM_O 15 KT MM.TS MM.K2g R15.S2 R15.S1 R15.P1 O2 O1 = true := by decide +kernel
theorem h0 : bM_O 15 KT MM.TS MM.K2g R15.S1 R15.S0 R15.P0 O1 O0 = true := by decide +kernel
theorem mid2_no13_15 : ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = 15 →
    P512S.OwnOK (valO_no13 (I := I) PWL.lastP 12) (P512S.tabQ O0 R15.S0.eO) :=
  mid2_no13 (q := 15) (by decide)
    (S := fun r => match r with | 0 => R15.S0 | 1 => R15.S1 | 2 => R15.S2 | 3 => R15.S3 | 4 => R15.S4 | 5 => R15.S5 | 6 => R15.S6 | 7 => R15.S7 | 8 => R15.S8 | 9 => R15.S9 | 10 => R15.S10 | 11 => R15.S11 | _ => R15.S12)
    (P := fun r => match r with | 0 => R15.P0 | 1 => R15.P1 | 2 => R15.P2 | 3 => R15.P3 | 4 => R15.P4 | 5 => R15.P5 | 6 => R15.P6 | 7 => R15.P7 | 8 => R15.P8 | 9 => R15.P9 | 10 => R15.P10 | _ => R15.P11)
    (O := fun r => match r with | 0 => O0 | 1 => O1 | 2 => O2 | 3 => O3 | 4 => O4 | 5 => O5 | 6 => O6 | 7 => O7 | 8 => O8 | 9 => O9 | 10 => O10 | _ => zero3 15)
    start15
    (fun r hr => by
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [R15.chk0, R15.chk1, R15.chk2, R15.chk3, R15.chk4, R15.chk5, R15.chk6, R15.chk7, R15.chk8, R15.chk9, R15.chk10, R15.chk11])
    (fun r hr => by
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10])
end M15

namespace M16
genNo13 16
theorem h10 : bM_O 16 KT MM.TS MM.K2g R16.S11 R16.S10 R16.P10 (zero3 16) O10 = true := by decide +kernel
theorem h9 : bM_O 16 KT MM.TS MM.K2g R16.S10 R16.S9 R16.P9 O10 O9 = true := by decide +kernel
theorem h8 : bM_O 16 KT MM.TS MM.K2g R16.S9 R16.S8 R16.P8 O9 O8 = true := by decide +kernel
theorem h7 : bM_O 16 KT MM.TS MM.K2g R16.S8 R16.S7 R16.P7 O8 O7 = true := by decide +kernel
theorem h6 : bM_O 16 KT MM.TS MM.K2g R16.S7 R16.S6 R16.P6 O7 O6 = true := by decide +kernel
theorem h5 : bM_O 16 KT MM.TS MM.K2g R16.S6 R16.S5 R16.P5 O6 O5 = true := by decide +kernel
theorem h4 : bM_O 16 KT MM.TS MM.K2g R16.S5 R16.S4 R16.P4 O5 O4 = true := by decide +kernel
theorem h3 : bM_O 16 KT MM.TS MM.K2g R16.S4 R16.S3 R16.P3 O4 O3 = true := by decide +kernel
theorem h2 : bM_O 16 KT MM.TS MM.K2g R16.S3 R16.S2 R16.P2 O3 O2 = true := by decide +kernel
theorem h1 : bM_O 16 KT MM.TS MM.K2g R16.S2 R16.S1 R16.P1 O2 O1 = true := by decide +kernel
theorem h0 : bM_O 16 KT MM.TS MM.K2g R16.S1 R16.S0 R16.P0 O1 O0 = true := by decide +kernel
theorem mid2_no13_16 : ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = 16 →
    P512S.OwnOK (valO_no13 (I := I) PWL.lastP 12) (P512S.tabQ O0 R16.S0.eO) :=
  mid2_no13 (q := 16) (by decide)
    (S := fun r => match r with | 0 => R16.S0 | 1 => R16.S1 | 2 => R16.S2 | 3 => R16.S3 | 4 => R16.S4 | 5 => R16.S5 | 6 => R16.S6 | 7 => R16.S7 | 8 => R16.S8 | 9 => R16.S9 | 10 => R16.S10 | 11 => R16.S11 | _ => R16.S12)
    (P := fun r => match r with | 0 => R16.P0 | 1 => R16.P1 | 2 => R16.P2 | 3 => R16.P3 | 4 => R16.P4 | 5 => R16.P5 | 6 => R16.P6 | 7 => R16.P7 | 8 => R16.P8 | 9 => R16.P9 | 10 => R16.P10 | _ => R16.P11)
    (O := fun r => match r with | 0 => O0 | 1 => O1 | 2 => O2 | 3 => O3 | 4 => O4 | 5 => O5 | 6 => O6 | 7 => O7 | 8 => O8 | 9 => O9 | 10 => O10 | _ => zero3 16)
    start16
    (fun r hr => by
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [R16.chk0, R16.chk1, R16.chk2, R16.chk3, R16.chk4, R16.chk5, R16.chk6, R16.chk7, R16.chk8, R16.chk9, R16.chk10, R16.chk11])
    (fun r hr => by
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10])
end M16

namespace M17
genNo13 17
theorem h10 : bM_O 17 KT MM.TS MM.K2g R17.S11 R17.S10 R17.P10 (zero3 17) O10 = true := by decide +kernel
theorem h9 : bM_O 17 KT MM.TS MM.K2g R17.S10 R17.S9 R17.P9 O10 O9 = true := by decide +kernel
theorem h8 : bM_O 17 KT MM.TS MM.K2g R17.S9 R17.S8 R17.P8 O9 O8 = true := by decide +kernel
theorem h7 : bM_O 17 KT MM.TS MM.K2g R17.S8 R17.S7 R17.P7 O8 O7 = true := by decide +kernel
theorem h6 : bM_O 17 KT MM.TS MM.K2g R17.S7 R17.S6 R17.P6 O7 O6 = true := by decide +kernel
theorem h5 : bM_O 17 KT MM.TS MM.K2g R17.S6 R17.S5 R17.P5 O6 O5 = true := by decide +kernel
theorem h4 : bM_O 17 KT MM.TS MM.K2g R17.S5 R17.S4 R17.P4 O5 O4 = true := by decide +kernel
theorem h3 : bM_O 17 KT MM.TS MM.K2g R17.S4 R17.S3 R17.P3 O4 O3 = true := by decide +kernel
theorem h2 : bM_O 17 KT MM.TS MM.K2g R17.S3 R17.S2 R17.P2 O3 O2 = true := by decide +kernel
theorem h1 : bM_O 17 KT MM.TS MM.K2g R17.S2 R17.S1 R17.P1 O2 O1 = true := by decide +kernel
theorem h0 : bM_O 17 KT MM.TS MM.K2g R17.S1 R17.S0 R17.P0 O1 O0 = true := by decide +kernel
theorem mid2_no13_17 : ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = 17 →
    P512S.OwnOK (valO_no13 (I := I) PWL.lastP 12) (P512S.tabQ O0 R17.S0.eO) :=
  mid2_no13 (q := 17) (by decide)
    (S := fun r => match r with | 0 => R17.S0 | 1 => R17.S1 | 2 => R17.S2 | 3 => R17.S3 | 4 => R17.S4 | 5 => R17.S5 | 6 => R17.S6 | 7 => R17.S7 | 8 => R17.S8 | 9 => R17.S9 | 10 => R17.S10 | 11 => R17.S11 | _ => R17.S12)
    (P := fun r => match r with | 0 => R17.P0 | 1 => R17.P1 | 2 => R17.P2 | 3 => R17.P3 | 4 => R17.P4 | 5 => R17.P5 | 6 => R17.P6 | 7 => R17.P7 | 8 => R17.P8 | 9 => R17.P9 | 10 => R17.P10 | _ => R17.P11)
    (O := fun r => match r with | 0 => O0 | 1 => O1 | 2 => O2 | 3 => O3 | 4 => O4 | 5 => O5 | 6 => O6 | 7 => O7 | 8 => O8 | 9 => O9 | 10 => O10 | _ => zero3 17)
    start17
    (fun r hr => by
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [R17.chk0, R17.chk1, R17.chk2, R17.chk3, R17.chk4, R17.chk5, R17.chk6, R17.chk7, R17.chk8, R17.chk9, R17.chk10, R17.chk11])
    (fun r hr => by
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10])
end M17

namespace M18
genNo13 18
theorem h10 : bM_O 18 KT MM.TS MM.K2g R18.S11 R18.S10 R18.P10 (zero3 18) O10 = true := by decide +kernel
theorem h9 : bM_O 18 KT MM.TS MM.K2g R18.S10 R18.S9 R18.P9 O10 O9 = true := by decide +kernel
theorem h8 : bM_O 18 KT MM.TS MM.K2g R18.S9 R18.S8 R18.P8 O9 O8 = true := by decide +kernel
theorem h7 : bM_O 18 KT MM.TS MM.K2g R18.S8 R18.S7 R18.P7 O8 O7 = true := by decide +kernel
theorem h6 : bM_O 18 KT MM.TS MM.K2g R18.S7 R18.S6 R18.P6 O7 O6 = true := by decide +kernel
theorem h5 : bM_O 18 KT MM.TS MM.K2g R18.S6 R18.S5 R18.P5 O6 O5 = true := by decide +kernel
theorem h4 : bM_O 18 KT MM.TS MM.K2g R18.S5 R18.S4 R18.P4 O5 O4 = true := by decide +kernel
theorem h3 : bM_O 18 KT MM.TS MM.K2g R18.S4 R18.S3 R18.P3 O4 O3 = true := by decide +kernel
theorem h2 : bM_O 18 KT MM.TS MM.K2g R18.S3 R18.S2 R18.P2 O3 O2 = true := by decide +kernel
theorem h1 : bM_O 18 KT MM.TS MM.K2g R18.S2 R18.S1 R18.P1 O2 O1 = true := by decide +kernel
theorem h0 : bM_O 18 KT MM.TS MM.K2g R18.S1 R18.S0 R18.P0 O1 O0 = true := by decide +kernel
theorem mid2_no13_18 : ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = 18 →
    P512S.OwnOK (valO_no13 (I := I) PWL.lastP 12) (P512S.tabQ O0 R18.S0.eO) :=
  mid2_no13 (q := 18) (by decide)
    (S := fun r => match r with | 0 => R18.S0 | 1 => R18.S1 | 2 => R18.S2 | 3 => R18.S3 | 4 => R18.S4 | 5 => R18.S5 | 6 => R18.S6 | 7 => R18.S7 | 8 => R18.S8 | 9 => R18.S9 | 10 => R18.S10 | 11 => R18.S11 | _ => R18.S12)
    (P := fun r => match r with | 0 => R18.P0 | 1 => R18.P1 | 2 => R18.P2 | 3 => R18.P3 | 4 => R18.P4 | 5 => R18.P5 | 6 => R18.P6 | 7 => R18.P7 | 8 => R18.P8 | 9 => R18.P9 | 10 => R18.P10 | _ => R18.P11)
    (O := fun r => match r with | 0 => O0 | 1 => O1 | 2 => O2 | 3 => O3 | 4 => O4 | 5 => O5 | 6 => O6 | 7 => O7 | 8 => O8 | 9 => O9 | 10 => O10 | _ => zero3 18)
    start18
    (fun r hr => by
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [R18.chk0, R18.chk1, R18.chk2, R18.chk3, R18.chk4, R18.chk5, R18.chk6, R18.chk7, R18.chk8, R18.chk9, R18.chk10, R18.chk11])
    (fun r hr => by
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10])
end M18

namespace M19
genNo13 19
theorem h10 : bM_O 19 KT MM.TS MM.K2g R19.S11 R19.S10 R19.P10 (zero3 19) O10 = true := by decide +kernel
theorem h9 : bM_O 19 KT MM.TS MM.K2g R19.S10 R19.S9 R19.P9 O10 O9 = true := by decide +kernel
theorem h8 : bM_O 19 KT MM.TS MM.K2g R19.S9 R19.S8 R19.P8 O9 O8 = true := by decide +kernel
theorem h7 : bM_O 19 KT MM.TS MM.K2g R19.S8 R19.S7 R19.P7 O8 O7 = true := by decide +kernel
theorem h6 : bM_O 19 KT MM.TS MM.K2g R19.S7 R19.S6 R19.P6 O7 O6 = true := by decide +kernel
theorem h5 : bM_O 19 KT MM.TS MM.K2g R19.S6 R19.S5 R19.P5 O6 O5 = true := by decide +kernel
theorem h4 : bM_O 19 KT MM.TS MM.K2g R19.S5 R19.S4 R19.P4 O5 O4 = true := by decide +kernel
theorem h3 : bM_O 19 KT MM.TS MM.K2g R19.S4 R19.S3 R19.P3 O4 O3 = true := by decide +kernel
theorem h2 : bM_O 19 KT MM.TS MM.K2g R19.S3 R19.S2 R19.P2 O3 O2 = true := by decide +kernel
theorem h1 : bM_O 19 KT MM.TS MM.K2g R19.S2 R19.S1 R19.P1 O2 O1 = true := by decide +kernel
theorem h0 : bM_O 19 KT MM.TS MM.K2g R19.S1 R19.S0 R19.P0 O1 O0 = true := by decide +kernel
theorem mid2_no13_19 : ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = 19 →
    P512S.OwnOK (valO_no13 (I := I) PWL.lastP 12) (P512S.tabQ O0 R19.S0.eO) :=
  mid2_no13 (q := 19) (by decide)
    (S := fun r => match r with | 0 => R19.S0 | 1 => R19.S1 | 2 => R19.S2 | 3 => R19.S3 | 4 => R19.S4 | 5 => R19.S5 | 6 => R19.S6 | 7 => R19.S7 | 8 => R19.S8 | 9 => R19.S9 | 10 => R19.S10 | 11 => R19.S11 | _ => R19.S12)
    (P := fun r => match r with | 0 => R19.P0 | 1 => R19.P1 | 2 => R19.P2 | 3 => R19.P3 | 4 => R19.P4 | 5 => R19.P5 | 6 => R19.P6 | 7 => R19.P7 | 8 => R19.P8 | 9 => R19.P9 | 10 => R19.P10 | _ => R19.P11)
    (O := fun r => match r with | 0 => O0 | 1 => O1 | 2 => O2 | 3 => O3 | 4 => O4 | 5 => O5 | 6 => O6 | 7 => O7 | 8 => O8 | 9 => O9 | 10 => O10 | _ => zero3 19)
    start19
    (fun r hr => by
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [R19.chk0, R19.chk1, R19.chk2, R19.chk3, R19.chk4, R19.chk5, R19.chk6, R19.chk7, R19.chk8, R19.chk9, R19.chk10, R19.chk11])
    (fun r hr => by
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10])
end M19

namespace M20
genNo13 20
theorem h10 : bM_O 20 KT MM.TS MM.K2g R20.S11 R20.S10 R20.P10 (zero3 20) O10 = true := by decide +kernel
theorem h9 : bM_O 20 KT MM.TS MM.K2g R20.S10 R20.S9 R20.P9 O10 O9 = true := by decide +kernel
theorem h8 : bM_O 20 KT MM.TS MM.K2g R20.S9 R20.S8 R20.P8 O9 O8 = true := by decide +kernel
theorem h7 : bM_O 20 KT MM.TS MM.K2g R20.S8 R20.S7 R20.P7 O8 O7 = true := by decide +kernel
theorem h6 : bM_O 20 KT MM.TS MM.K2g R20.S7 R20.S6 R20.P6 O7 O6 = true := by decide +kernel
theorem h5 : bM_O 20 KT MM.TS MM.K2g R20.S6 R20.S5 R20.P5 O6 O5 = true := by decide +kernel
theorem h4 : bM_O 20 KT MM.TS MM.K2g R20.S5 R20.S4 R20.P4 O5 O4 = true := by decide +kernel
theorem h3 : bM_O 20 KT MM.TS MM.K2g R20.S4 R20.S3 R20.P3 O4 O3 = true := by decide +kernel
theorem h2 : bM_O 20 KT MM.TS MM.K2g R20.S3 R20.S2 R20.P2 O3 O2 = true := by decide +kernel
theorem h1 : bM_O 20 KT MM.TS MM.K2g R20.S2 R20.S1 R20.P1 O2 O1 = true := by decide +kernel
theorem h0 : bM_O 20 KT MM.TS MM.K2g R20.S1 R20.S0 R20.P0 O1 O0 = true := by decide +kernel
theorem mid2_no13_20 : ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = 20 →
    P512S.OwnOK (valO_no13 (I := I) PWL.lastP 12) (P512S.tabQ O0 R20.S0.eO) :=
  mid2_no13 (q := 20) (by decide)
    (S := fun r => match r with | 0 => R20.S0 | 1 => R20.S1 | 2 => R20.S2 | 3 => R20.S3 | 4 => R20.S4 | 5 => R20.S5 | 6 => R20.S6 | 7 => R20.S7 | 8 => R20.S8 | 9 => R20.S9 | 10 => R20.S10 | 11 => R20.S11 | _ => R20.S12)
    (P := fun r => match r with | 0 => R20.P0 | 1 => R20.P1 | 2 => R20.P2 | 3 => R20.P3 | 4 => R20.P4 | 5 => R20.P5 | 6 => R20.P6 | 7 => R20.P7 | 8 => R20.P8 | 9 => R20.P9 | 10 => R20.P10 | _ => R20.P11)
    (O := fun r => match r with | 0 => O0 | 1 => O1 | 2 => O2 | 3 => O3 | 4 => O4 | 5 => O5 | 6 => O6 | 7 => O7 | 8 => O8 | 9 => O9 | 10 => O10 | _ => zero3 20)
    start20
    (fun r hr => by
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [R20.chk0, R20.chk1, R20.chk2, R20.chk3, R20.chk4, R20.chk5, R20.chk6, R20.chk7, R20.chk8, R20.chk9, R20.chk10, R20.chk11])
    (fun r hr => by
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10])
end M20

namespace M21
genNo13 21
theorem h10 : bM_O 21 KT MM.TS MM.K2g R21.S11 R21.S10 R21.P10 (zero3 21) O10 = true := by decide +kernel
theorem h9 : bM_O 21 KT MM.TS MM.K2g R21.S10 R21.S9 R21.P9 O10 O9 = true := by decide +kernel
theorem h8 : bM_O 21 KT MM.TS MM.K2g R21.S9 R21.S8 R21.P8 O9 O8 = true := by decide +kernel
theorem h7 : bM_O 21 KT MM.TS MM.K2g R21.S8 R21.S7 R21.P7 O8 O7 = true := by decide +kernel
theorem h6 : bM_O 21 KT MM.TS MM.K2g R21.S7 R21.S6 R21.P6 O7 O6 = true := by decide +kernel
theorem h5 : bM_O 21 KT MM.TS MM.K2g R21.S6 R21.S5 R21.P5 O6 O5 = true := by decide +kernel
theorem h4 : bM_O 21 KT MM.TS MM.K2g R21.S5 R21.S4 R21.P4 O5 O4 = true := by decide +kernel
theorem h3 : bM_O 21 KT MM.TS MM.K2g R21.S4 R21.S3 R21.P3 O4 O3 = true := by decide +kernel
theorem h2 : bM_O 21 KT MM.TS MM.K2g R21.S3 R21.S2 R21.P2 O3 O2 = true := by decide +kernel
theorem h1 : bM_O 21 KT MM.TS MM.K2g R21.S2 R21.S1 R21.P1 O2 O1 = true := by decide +kernel
theorem h0 : bM_O 21 KT MM.TS MM.K2g R21.S1 R21.S0 R21.P0 O1 O0 = true := by decide +kernel
theorem mid2_no13_21 : ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = 21 →
    P512S.OwnOK (valO_no13 (I := I) PWL.lastP 12) (P512S.tabQ O0 R21.S0.eO) :=
  mid2_no13 (q := 21) (by decide)
    (S := fun r => match r with | 0 => R21.S0 | 1 => R21.S1 | 2 => R21.S2 | 3 => R21.S3 | 4 => R21.S4 | 5 => R21.S5 | 6 => R21.S6 | 7 => R21.S7 | 8 => R21.S8 | 9 => R21.S9 | 10 => R21.S10 | 11 => R21.S11 | _ => R21.S12)
    (P := fun r => match r with | 0 => R21.P0 | 1 => R21.P1 | 2 => R21.P2 | 3 => R21.P3 | 4 => R21.P4 | 5 => R21.P5 | 6 => R21.P6 | 7 => R21.P7 | 8 => R21.P8 | 9 => R21.P9 | 10 => R21.P10 | _ => R21.P11)
    (O := fun r => match r with | 0 => O0 | 1 => O1 | 2 => O2 | 3 => O3 | 4 => O4 | 5 => O5 | 6 => O6 | 7 => O7 | 8 => O8 | 9 => O9 | 10 => O10 | _ => zero3 21)
    start21
    (fun r hr => by
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [R21.chk0, R21.chk1, R21.chk2, R21.chk3, R21.chk4, R21.chk5, R21.chk6, R21.chk7, R21.chk8, R21.chk9, R21.chk10, R21.chk11])
    (fun r hr => by
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10])
end M21

namespace M22
genNo13 22
theorem h10 : bM_O 22 KT MM.TS MM.K2g R22.S11 R22.S10 R22.P10 (zero3 22) O10 = true := by decide +kernel
theorem h9 : bM_O 22 KT MM.TS MM.K2g R22.S10 R22.S9 R22.P9 O10 O9 = true := by decide +kernel
theorem h8 : bM_O 22 KT MM.TS MM.K2g R22.S9 R22.S8 R22.P8 O9 O8 = true := by decide +kernel
theorem h7 : bM_O 22 KT MM.TS MM.K2g R22.S8 R22.S7 R22.P7 O8 O7 = true := by decide +kernel
theorem h6 : bM_O 22 KT MM.TS MM.K2g R22.S7 R22.S6 R22.P6 O7 O6 = true := by decide +kernel
theorem h5 : bM_O 22 KT MM.TS MM.K2g R22.S6 R22.S5 R22.P5 O6 O5 = true := by decide +kernel
theorem h4 : bM_O 22 KT MM.TS MM.K2g R22.S5 R22.S4 R22.P4 O5 O4 = true := by decide +kernel
theorem h3 : bM_O 22 KT MM.TS MM.K2g R22.S4 R22.S3 R22.P3 O4 O3 = true := by decide +kernel
theorem h2 : bM_O 22 KT MM.TS MM.K2g R22.S3 R22.S2 R22.P2 O3 O2 = true := by decide +kernel
theorem h1 : bM_O 22 KT MM.TS MM.K2g R22.S2 R22.S1 R22.P1 O2 O1 = true := by decide +kernel
theorem h0 : bM_O 22 KT MM.TS MM.K2g R22.S1 R22.S0 R22.P0 O1 O0 = true := by decide +kernel
theorem mid2_no13_22 : ∀ (I : Type) [Fintype I] [DecidableEq I], Fintype.card I = 22 →
    P512S.OwnOK (valO_no13 (I := I) PWL.lastP 12) (P512S.tabQ O0 R22.S0.eO) :=
  mid2_no13 (q := 22) (by decide)
    (S := fun r => match r with | 0 => R22.S0 | 1 => R22.S1 | 2 => R22.S2 | 3 => R22.S3 | 4 => R22.S4 | 5 => R22.S5 | 6 => R22.S6 | 7 => R22.S7 | 8 => R22.S8 | 9 => R22.S9 | 10 => R22.S10 | 11 => R22.S11 | _ => R22.S12)
    (P := fun r => match r with | 0 => R22.P0 | 1 => R22.P1 | 2 => R22.P2 | 3 => R22.P3 | 4 => R22.P4 | 5 => R22.P5 | 6 => R22.P6 | 7 => R22.P7 | 8 => R22.P8 | 9 => R22.P9 | 10 => R22.P10 | _ => R22.P11)
    (O := fun r => match r with | 0 => O0 | 1 => O1 | 2 => O2 | 3 => O3 | 4 => O4 | 5 => O5 | 6 => O6 | 7 => O7 | 8 => O8 | 9 => O9 | 10 => O10 | _ => zero3 22)
    start22
    (fun r hr => by
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [R22.chk0, R22.chk1, R22.chk2, R22.chk3, R22.chk4, R22.chk5, R22.chk6, R22.chk7, R22.chk8, R22.chk9, R22.chk10, R22.chk11])
    (fun r hr => by
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10])
end M22

end PWS
