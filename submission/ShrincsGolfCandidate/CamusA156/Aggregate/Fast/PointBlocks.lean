import ShrincsGolfCandidate.CamusA156.Base.Bounds
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.Vanish
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.Start
import ShrincsGolfCandidate.CamusA156.Aggregate.Fast.PointCore

set_option autoImplicit false
set_option maxRecDepth 29900
set_option maxHeartbeats 800000
set_option Elab.async false

noncomputable section
namespace FastPoint

open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.Window A156.RowsClosed.WindowSound1
open A156.RowsClosed.WindowSound4 (Hit)
open ShrincsGolfCandidate.M_06c729b1d916a1af.AggregateRing
open ShrincsGolfCandidate.M_8a6cd662e3d1aaf5.AggregateBasis
open ShrincsGolfCandidate.M_8a6cd662e3d1aaf5.AggregateMoment
open ShrincsGolfCandidate.M_35c8e49272fde6d5
open ShrincsGolfCandidate.M_fbc3a77d81a3cdbe.AggregateOffers
open ShrincsGolfCandidate.M_ac7a6ce3c51b6faf.AggregateRatesBook
open ShrincsGolfCandidate.M_69c5c9e117fe512c.AggregateFlow (force force_eq invoiceQ lineAt k0 k1 peak exactAt)
open ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard
open ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateGuard
open ShrincsGolfCandidate.M_c41ab0cf0b334f31
open ShrincsGolfCandidate.M_9f3983791676cb13

-- SECTION 8: `BlockSplit`, `MTree`/`RPlan`, `LTree`/`LGroup` → `ctotal (program ...)`
-- =========================================================================

-- 8.1 `ctotal` algebra and `MTree` / `BChunk` / `RTree` / `LTree` / `WChunk` linearity

theorem ctotal_nil {α : Type} (f : α → Nat) : ctotal [] f = 0 := rfl

theorem ctotal_cons {α : Type} (a : α) (as : List α) (f : α → Nat) :
    ctotal (a :: as) f = f a + ctotal as f := rfl

theorem ctotal_append {α : Type} (xs ys : List α) (f : α → Nat) :
    ctotal (xs ++ ys) f = ctotal xs f + ctotal ys f := by
  induction xs with
  | nil => simp [ctotal_nil]
  | cons a as ih => rw [List.cons_append, ctotal_cons, ctotal_cons, ih, Nat.add_assoc]

theorem ctotal_flatMap {α β : Type} (xs : List α) (g : α → List β) (f : β → Nat) :
    ctotal (xs.flatMap g) f = ctotal xs (fun x => ctotal (g x) f) := by
  induction xs with
  | nil => rfl
  | cons a as ih => rw [List.flatMap_cons, ctotal_append, ctotal_cons, ih]

theorem ctotal_map {α β : Type} (xs : List α) (g : α → β) (f : β → Nat) :
    ctotal (xs.map g) f = ctotal xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons a as ih => rw [List.map_cons, ctotal_cons, ctotal_cons, ih]

theorem ctotal_filter {α : Type} (xs : List α) (p : α → Bool) (f : α → Nat) :
    ctotal (xs.filter p) f = ctotal xs (fun x => if p x then f x else 0) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [List.filter_cons, ctotal_cons]
    cases p a <;> simp [ctotal_cons, ih]

theorem ctotal_add {α : Type} (xs : List α) (f g : α → Nat) :
    ctotal xs (fun x => f x + g x) = ctotal xs f + ctotal xs g := by
  induction xs with
  | nil => rfl
  | cons a as ih => rw [ctotal_cons, ctotal_cons, ctotal_cons, ih]; ac_rfl

theorem ctotal_zero {α : Type} (xs : List α) : ctotal xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons a as ih => rw [ctotal_cons, Nat.zero_add, ih]

theorem ctotal_congr {α : Type} {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x = g x) : ctotal xs f = ctotal xs g := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [ctotal_cons, ctotal_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem ctotal_le_mul {α : Type} {xs : List α} {f : α → Nat} {B : Nat}
    (h : ∀ x ∈ xs, f x ≤ B) : ctotal xs f ≤ xs.length * B := by
  induction xs with
  | nil => simp [ctotal_nil]
  | cons a as ih =>
    rw [ctotal_cons, List.length_cons, Nat.succ_mul, Nat.add_comm (as.length * B) B]
    exact Nat.add_le_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem ctotal_mul_left {α : Type} (xs : List α) (c : Nat) (f : α → Nat) :
    ctotal xs (fun x => c * f x) = c * ctotal xs f := by
  induction xs with
  | nil => simp [ctotal_nil]
  | cons a as ih => rw [ctotal_cons, ctotal_cons, ih, Nat.mul_add]

theorem ctotal_split_bool {α : Type} (xs : List α) (p : α → Bool) (f : α → Nat) :
    ctotal xs f = ctotal (xs.filter (fun x => p x == false)) f +
                  ctotal (xs.filter (fun x => p x == true)) f := by
  rw [ctotal_filter, ctotal_filter, ← ctotal_add]
  apply ctotal_congr; intro x _; cases p x <;> simp

def MTreeOk : MTree → Prop
  | .nil => True
  | .node key p kc _ l r => key = mkey p kc ∧ p < 52 ∧ kc < 7 ∧ MTreeOk l ∧ MTreeOk r

def evalMTree (P : Nat → Nat → Nat) : MTree → Nat
  | .nil => 0
  | .node _ p kc m l r => evalMTree P l + P p kc * m + evalMTree P r

def evalMList (P : Nat → Nat → Nat) : MList → Nat
  | .nil => 0
  | .cons p kc m r => P p kc * m + evalMList P r

def evalBChunkSpec (P : Nat → Nat → Nat) (ch : BChunk) : Nat :=
  BChunk.rec
    0
    (fun p0 k0 m0 => Nat.mul (P p0 k0) m0)
    (fun p0 k0 m0 p1 k1 m1 =>
      Nat.add (Nat.mul (P p0 k0) m0) (Nat.mul (P p1 k1) m1))
    (fun p0 k0 m0 p1 k1 m1 p2 k2 m2 =>
      Nat.add (Nat.mul (P p0 k0) m0) (Nat.add (Nat.mul (P p1 k1) m1) (Nat.mul (P p2 k2) m2)))
    (fun p0 k0 m0 p1 k1 m1 p2 k2 m2 p3 k3 m3 =>
      Nat.add (Nat.mul (P p0 k0) m0) (Nat.add (Nat.mul (P p1 k1) m1)
      (Nat.add (Nat.mul (P p2 k2) m2) (Nat.mul (P p3 k3) m3))))
    (fun p0 k0 m0 p1 k1 m1 p2 k2 m2 p3 k3 m3 p4 k4 m4 =>
      Nat.add (Nat.mul (P p0 k0) m0) (Nat.add (Nat.mul (P p1 k1) m1)
      (Nat.add (Nat.mul (P p2 k2) m2) (Nat.add (Nat.mul (P p3 k3) m3) (Nat.mul (P p4 k4) m4)))))
    (fun p0 k0 m0 p1 k1 m1 p2 k2 m2 p3 k3 m3 p4 k4 m4 p5 k5 m5 =>
      Nat.add (Nat.mul (P p0 k0) m0) (Nat.add (Nat.mul (P p1 k1) m1)
      (Nat.add (Nat.mul (P p2 k2) m2) (Nat.add (Nat.mul (P p3 k3) m3)
      (Nat.add (Nat.mul (P p4 k4) m4) (Nat.mul (P p5 k5) m5))))))
    (fun p0 k0 m0 p1 k1 m1 p2 k2 m2 p3 k3 m3 p4 k4 m4 p5 k5 m5 p6 k6 m6 =>
      Nat.add (Nat.mul (P p0 k0) m0) (Nat.add (Nat.mul (P p1 k1) m1)
      (Nat.add (Nat.mul (P p2 k2) m2) (Nat.add (Nat.mul (P p3 k3) m3)
      (Nat.add (Nat.mul (P p4 k4) m4) (Nat.add (Nat.mul (P p5 k5) m5) (Nat.mul (P p6 k6) m6)))))))
    (fun p0 k0 m0 p1 k1 m1 p2 k2 m2 p3 k3 m3 p4 k4 m4 p5 k5 m5 p6 k6 m6 p7 k7 m7 _ rec =>
      Nat.add (Nat.mul (P p0 k0) m0) (Nat.add (Nat.mul (P p1 k1) m1)
      (Nat.add (Nat.mul (P p2 k2) m2) (Nat.add (Nat.mul (P p3 k3) m3)
      (Nat.add (Nat.mul (P p4 k4) m4) (Nat.add (Nat.mul (P p5 k5) m5)
      (Nat.add (Nat.mul (P p6 k6) m6) (Nat.add (Nat.mul (P p7 k7) m7) rec))))))))
    ch

theorem addMTree_ok {key p kc mac : Nat} {t : MTree}
    (hk : key = mkey p kc) (hp : p < 52) (hkc : kc < 7) (ht : MTreeOk t) :
    MTreeOk (addMTree key p kc mac t) := by
  induction t with
  | nil => exact ⟨hk, hp, hkc, trivial, trivial⟩
  | node k pk kck m l r ihl ihr =>
    obtain ⟨hk', hpk, hkck, hl, hr⟩ := ht
    change MTreeOk (Bool.rec (Bool.rec (.node k pk kck m l (addMTree key p kc mac r))
      (.node k pk kck m (addMTree key p kc mac l) r) (Nat.blt key k))
      (.node k pk kck (Nat.add m mac) l r) (Nat.beq key k))
    rw [bool_rec_eq, bool_rec_eq]
    split
    · exact ⟨hk', hpk, hkck, hl, hr⟩
    · split
      · exact ⟨hk', hpk, hkck, ihl hl, hr⟩
      · exact ⟨hk', hpk, hkck, hl, ihr hr⟩

theorem evalMTree_addMTree (P : Nat → Nat → Nat) {key p kc mac : Nat} {t : MTree}
    (hk : key = mkey p kc) (hp : p < 52) (hkc : kc < 7) (ht : MTreeOk t) :
    evalMTree P (addMTree key p kc mac t) = evalMTree P t + P p kc * mac := by
  induction t with
  | nil => simp [addMTree, evalMTree]
  | node k pk kck m l r ihl ihr =>
    obtain ⟨hk', hpk, hkck, hl, hr⟩ := ht
    change evalMTree P (Bool.rec (Bool.rec (.node k pk kck m l (addMTree key p kc mac r))
      (.node k pk kck m (addMTree key p kc mac l) r) (Nat.blt key k))
      (.node k pk kck (Nat.add m mac) l r) (Nat.beq key k)) = _
    rw [bool_rec_eq, bool_rec_eq]
    split
    · next heq =>
      have hk_eq : mkey p kc = mkey pk kck := by rw [← hk, ← hk']; exact Nat.eq_of_beq_eq_true heq
      obtain ⟨rfl, rfl⟩ := mkey_inj hp hkc hpk hkck hk_eq
      simp only [evalMTree, nat_add_eq, Nat.mul_add]; ac_rfl
    · split
      · simp only [evalMTree, ihl hl]; ac_rfl
      · simp only [evalMTree, ihr hr]; ac_rfl

theorem addMTreePK_ok {p kc mac : Nat} {t : MTree}
    (hp : p < 52) (hkc : kc < 7) (ht : MTreeOk t) :
    MTreeOk (addMTreePK p kc mac t) := by
  unfold addMTreePK; rw [bindN_eq]; exact addMTree_ok rfl hp hkc ht

theorem evalMTree_addMTreePK (P : Nat → Nat → Nat) {p kc mac : Nat} {t : MTree}
    (hp : p < 52) (hkc : kc < 7) (ht : MTreeOk t) :
    evalMTree P (addMTreePK p kc mac t) = evalMTree P t + P p kc * mac := by
  unfold addMTreePK; rw [bindN_eq]; exact evalMTree_addMTree P rfl hp hkc ht

theorem evalMList_flattenMTreeAux (P : Nat → Nat → Nat) (t : MTree) (acc : MList) :
    evalMList P (flattenMTreeAux t acc) = evalMTree P t + evalMList P acc := by
  induction t generalizing acc with
  | nil => simp [flattenMTreeAux, evalMTree]
  | node _ p kc m l r ihl ihr =>
    change evalMList P (flattenMTreeAux l (.cons p kc m (flattenMTreeAux r acc))) = _
    rw [ihl, evalMList, ihr, evalMTree]; ac_rfl

theorem evalBChunkSpec_mlistToBChunk (P : Nat → Nat → Nat) (l : MList) :
    evalBChunkSpec P (mlistToBChunk l) = evalMList P l := by
  match l with
  | .nil => rfl
  | .cons _ _ _ .nil => simp [mlistToBChunk, evalBChunkSpec, evalMList]
  | .cons _ _ _ (.cons _ _ _ .nil) => simp [mlistToBChunk, evalBChunkSpec, evalMList]
  | .cons _ _ _ (.cons _ _ _ (.cons _ _ _ .nil)) => simp [mlistToBChunk, evalBChunkSpec, evalMList]
  | .cons _ _ _ (.cons _ _ _ (.cons _ _ _ (.cons _ _ _ .nil))) => simp [mlistToBChunk, evalBChunkSpec, evalMList]
  | .cons _ _ _ (.cons _ _ _ (.cons _ _ _ (.cons _ _ _ (.cons _ _ _ .nil)))) => simp [mlistToBChunk, evalBChunkSpec, evalMList]
  | .cons _ _ _ (.cons _ _ _ (.cons _ _ _ (.cons _ _ _ (.cons _ _ _ (.cons _ _ _ .nil))))) => simp [mlistToBChunk, evalBChunkSpec, evalMList]
  | .cons _ _ _ (.cons _ _ _ (.cons _ _ _ (.cons _ _ _ (.cons _ _ _ (.cons _ _ _ (.cons _ _ _ .nil)))))) =>
    simp [mlistToBChunk, evalBChunkSpec, evalMList]
  | .cons p0 k0 m0 (.cons p1 k1 m1 (.cons p2 k2 m2 (.cons p3 k3 m3 (.cons p4 k4 m4 (.cons p5 k5 m5 (.cons p6 k6 m6 (.cons p7 k7 m7 r))))))) =>
    change Nat.add (Nat.mul (P p0 k0) m0) (Nat.add (Nat.mul (P p1 k1) m1)
      (Nat.add (Nat.mul (P p2 k2) m2) (Nat.add (Nat.mul (P p3 k3) m3)
      (Nat.add (Nat.mul (P p4 k4) m4) (Nat.add (Nat.mul (P p5 k5) m5)
      (Nat.add (Nat.mul (P p6 k6) m6) (Nat.add (Nat.mul (P p7 k7) m7) (evalBChunkSpec P (mlistToBChunk r))))))))) = _
    rw [evalBChunkSpec_mlistToBChunk P r]; rfl

theorem evalBChunkSpec_mtreeToBChunk (P : Nat → Nat → Nat) (t : MTree) :
    evalBChunkSpec P (mtreeToBChunk t) = evalMTree P t := by
  unfold mtreeToBChunk
  rw [evalBChunkSpec_mlistToBChunk, evalMList_flattenMTreeAux, evalMList, Nat.add_zero]

theorem bchunkIsNil_zero (P : Nat → Nat → Nat) {ch : BChunk} (h : bchunkIsNil ch = true) :
    evalBChunkSpec P ch = 0 := by
  cases ch <;> first | rfl | cases h

theorem evalBChunkNH_eq_spec (q : Stage) (z yStep : Nat) (ch : BChunk) :
    evalBChunkNH q z yStep ch = evalBChunkSpec (fun p kc => priceAtIdx q z p (Nat.add yStep kc)) ch := rfl

theorem evalBChunkH_eq_spec (q : Stage) (z yStep : Nat) (ch : BChunk) :
    evalBChunkH q z yStep ch = evalBChunkSpec (fun p kc => priceAtIdx q z (Nat.add p 3) (Nat.add yStep kc)) ch := rfl

theorem evalBChunkHead_eq_spec (q : Stage) (z yStep : Nat) (hd : Bool) (ch : BChunk) :
    evalBChunkHead q z yStep hd ch =
      evalBChunkSpec (fun p kc => if hd then priceAtIdx q z (Nat.add p 3) (Nat.add yStep kc)
                                  else priceAtIdx q z p (Nat.add yStep kc)) ch := by
  cases hd <;> rfl

theorem gEvalBChunk_eq_spec (q : Stage) (z : Nat) (late d_inc : Bool) (i_row m cls step : Nat) (ch : BChunk) :
    gEvalBChunk q z late d_inc i_row m cls step ch =
      evalBChunkSpec (fun p kc => gPrice q z late d_inc i_row m cls p step kc) ch := rfl

def dotRSpecSpec (S : Nat → Bool → Nat × Nat) (PNH PH : Nat → Nat → Nat) (rs : RSpec) : Nat :=
  RSpec.rec
    0
    (fun r ac0 bNH bH _ rec =>
      let ac := Nat.add (Nat.add ac0 (evalBChunkSpec PNH bNH)) (evalBChunkSpec PH bH)
      Nat.add (Bool.rec (dotStockAC (S r false) ac) 0 (Nat.beq ac 0)) rec)
    rs

theorem dotStockAC_zero (st : Nat × Nat) : dotStockAC st 0 = 0 := by
  rcases st with ⟨s1, s2⟩; unfold dotStockAC; dsimp only
  change s1 * (0 &&& mask1024) + s2 * (0 >>> 1024) = 0
  rw [Nat.zero_and, Nat.shiftRight_eq_div_pow, Nat.zero_div, Nat.mul_zero, Nat.mul_zero]

theorem dotStock_zero (st : Nat × Nat) : dotStock st 0 = 0 := by
  rcases st with ⟨s1, s2⟩; unfold dotStock; dsimp only
  change s1 * (0 &&& maskVec) + s2 * (0 >>> 5760) = 0
  rw [Nat.zero_and, Nat.shiftRight_eq_div_pow, Nat.zero_div, Nat.mul_zero, Nat.mul_zero]

theorem dotStockAC_packs {a c u : Nat} (h : packs 1024 a c u) (st : Nat × Nat) :
    dotStockAC st u = st.1 * a + st.2 * c :=
  packs_dot h st

theorem dotStock_packs {a c u : Nat} (h : packs 5760 a c u) (st : Nat × Nat) :
    dotStock st u = st.1 * a + st.2 * c :=
  packs_dot h st

def RTreeValid (S : Nat → Bool → Nat × Nat) (PNH PH : Nat → Nat → Nat) :
    RTree → Nat → Nat → Prop
  | .nil, val, lo => val = 0 ∧ lo = 0
  | .node r a0 c0 psNH psH l rT, val, lo =>
    ∃ vl ll vr lr A C,
      RTreeValid S PNH PH l vl ll ∧ RTreeValid S PNH PH rT vr lr ∧
      MTreeOk psNH ∧ MTreeOk psH ∧
      packs 1024 A C (Nat.add (Nat.add (Nat.mul a0 Q192) (Nat.shiftLeft (Nat.mul c0 Q192) 1024))
                              (Nat.add (evalMTree PNH psNH) (evalMTree PH psH))) ∧
      val = vl + ((S r false).1 * A + (S r false).2 * C) + vr ∧
      lo = ll + A + lr

theorem dotRSpecSpec_cons (S : Nat → Bool → Nat × Nat) (PNH PH : Nat → Nat → Nat)
    (r ac0 : Nat) (bNH bH : BChunk) (rest : RSpec) :
    dotRSpecSpec S PNH PH (.cons r ac0 bNH bH rest) =
      Nat.add
        (Bool.rec
          (dotStockAC (S r false) (Nat.add (Nat.add ac0 (evalBChunkSpec PNH bNH)) (evalBChunkSpec PH bH)))
          0
          (Nat.beq (Nat.add (Nat.add ac0 (evalBChunkSpec PNH bNH)) (evalBChunkSpec PH bH)) 0))
        (dotRSpecSpec S PNH PH rest) := rfl

theorem flattenRTreeAux_node (r a0 c0 : Nat) (psNH psH : MTree) (l rT : RTree) (acc : RSpec) :
    flattenRTreeAux (.node r a0 c0 psNH psH l rT) acc =
      flattenRTreeAux l (.cons r
        (Nat.add (Nat.mul a0 Q192) (Nat.shiftLeft (Nat.mul c0 Q192) 1024))
        (mtreeToBChunk psNH) (mtreeToBChunk psH) (flattenRTreeAux rT acc)) := rfl

theorem addRTree_node (rv kind p kc ac r a0 c0 : Nat) (psNH psH : MTree) (l rT : RTree) :
    addRTree rv kind p kc ac (.node r a0 c0 psNH psH l rT) =
      Bool.rec
        (Bool.rec (.node r a0 c0 psNH psH l (addRTree rv kind p kc ac rT))
                  (.node r a0 c0 psNH psH (addRTree rv kind p kc ac l) rT) (Nat.blt rv r))
        (Bool.rec
          (Bool.rec
            (.node r a0 c0 psNH (addMTreePK p kc ac psH) l rT)
            (.node r a0 c0 (addMTreePK p kc ac psNH) psH l rT) (Nat.beq kind 1))
          (.node r (Nat.add a0 (Nat.land ac mask1024)) (Nat.add c0 (Nat.shiftRight ac 1024)) psNH psH l rT)
          (Nat.beq kind 0))
        (Nat.beq rv r) := rfl

theorem addRTree_nil_1 (rv p kc ac : Nat) :
    addRTree rv 1 p kc ac .nil = .node rv 0 0 (addMTreePK p kc ac .nil) .nil .nil .nil := rfl

theorem addRTree_nil_2 (rv p kc ac : Nat) :
    addRTree rv 2 p kc ac .nil = .node rv 0 0 .nil (addMTreePK p kc ac .nil) .nil .nil := rfl

theorem addRTree_node_eq_0 (r p kc ac a0 c0 : Nat) (psNH psH : MTree) (l rT : RTree) :
    addRTree r 0 p kc ac (.node r a0 c0 psNH psH l rT) =
      .node r (Nat.add a0 (Nat.land ac mask1024)) (Nat.add c0 (Nat.shiftRight ac 1024)) psNH psH l rT := by
  rw [addRTree_node, Nat.beq_refl r]; rfl

theorem addRTree_node_eq_1 (r p kc ac a0 c0 : Nat) (psNH psH : MTree) (l rT : RTree) :
    addRTree r 1 p kc ac (.node r a0 c0 psNH psH l rT) =
      .node r a0 c0 (addMTreePK p kc ac psNH) psH l rT := by
  rw [addRTree_node, Nat.beq_refl r]; rfl

theorem addRTree_node_eq_2 (r p kc ac a0 c0 : Nat) (psNH psH : MTree) (l rT : RTree) :
    addRTree r 2 p kc ac (.node r a0 c0 psNH psH l rT) =
      .node r a0 c0 psNH (addMTreePK p kc ac psH) l rT := by
  rw [addRTree_node, Nat.beq_refl r]; rfl

theorem addRTree_node_ne (rv kind p kc ac r a0 c0 : Nat) (psNH psH : MTree) (l rT : RTree)
    (hne : Nat.beq rv r = false) :
    addRTree rv kind p kc ac (.node r a0 c0 psNH psH l rT) =
      Bool.rec (.node r a0 c0 psNH psH l (addRTree rv kind p kc ac rT))
               (.node r a0 c0 psNH psH (addRTree rv kind p kc ac l) rT) (Nat.blt rv r) := by
  rw [addRTree_node, hne]

theorem dotStockAC_ite (st : Nat × Nat) (u : Nat) :
    Bool.rec (dotStockAC st u) 0 (Nat.beq u 0) = dotStockAC st u := by
  cases h : Nat.beq u 0
  · rfl
  · rw [Nat.eq_of_beq_eq_true h, dotStockAC_zero]

theorem dotStock_ite (st : Nat × Nat) (u : Nat) :
    Bool.rec (dotStock st u) 0 (Nat.beq u 0) = dotStock st u := by
  cases h : Nat.beq u 0
  · rfl
  · rw [Nat.eq_of_beq_eq_true h, dotStock_zero]

theorem dotRSpecSpec_cons_clean (S : Nat → Bool → Nat × Nat) (PNH PH : Nat → Nat → Nat)
    (r ac0 : Nat) (bNH bH : BChunk) (rest : RSpec) :
    dotRSpecSpec S PNH PH (.cons r ac0 bNH bH rest) =
      Nat.add (dotStockAC (S r false) (Nat.add (Nat.add ac0 (evalBChunkSpec PNH bNH)) (evalBChunkSpec PH bH)))
        (dotRSpecSpec S PNH PH rest) := by
  rw [dotRSpecSpec_cons, dotStockAC_ite]

theorem dotRSpecSpec_flattenRTreeAux (S : Nat → Bool → Nat × Nat) (PNH PH : Nat → Nat → Nat)
    {rt : RTree} {val lo : Nat} (hv : RTreeValid S PNH PH rt val lo) (acc : RSpec) :
    dotRSpecSpec S PNH PH (flattenRTreeAux rt acc) = val + dotRSpecSpec S PNH PH acc := by
  induction rt generalizing val lo acc with
  | nil =>
    obtain ⟨rfl, rfl⟩ := hv; exact (Nat.zero_add _).symm
  | node r a0 c0 psNH psH l rT ihl ihr =>
    obtain ⟨vl, ll, vr, lr, A, C, hvl, hvr, _, _, hpk, rfl, _⟩ := hv
    rw [flattenRTreeAux_node, ihl hvl, dotRSpecSpec_cons_clean, ihr hvr,
        evalBChunkSpec_mtreeToBChunk, evalBChunkSpec_mtreeToBChunk]
    have hpk' : packs 1024 A C (Nat.add (Nat.add (Nat.add (Nat.mul a0 Q192) (Nat.shiftLeft (Nat.mul c0 Q192) 1024))
        (evalMTree PNH psNH)) (evalMTree PH psH)) := by
      rw [nat_add_eq, nat_add_eq, nat_add_eq, Nat.add_assoc]; exact hpk
    rw [dotStockAC_packs hpk']
    simp only [nat_add_eq]; ac_rfl

theorem add_lt_of_le_lt {a b c B : Nat} (hle : a ≤ b) (hlt : b + c < B) : a + c < B :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_right hle c) hlt

theorem bool_if_eq_beq (b x : Bool) : (if b = true then x else !x) = (x == b) := by
  cases b <;> cases x <;> rfl

theorem ctotal_filter_perm8 {α : Type} (p : α → Bool) (f : α → Nat)
    (a0 a1 a2 a3 a4 a5 a6 a7 : α) (xs ys : List α) :
    ctotal ((a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: (xs ++ ys)).filter p) f =
    ctotal ((xs ++ a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: a0 :: ys).filter p) f := by
  simp only [ctotal_filter, ctotal_append, ctotal_cons]; ac_rfl

theorem RTreeValid_addRTree (S : Nat → Bool → Nat × Nat) (PNH PH : Nat → Nat → Nat)
    {rt : RTree} {val lo rv kind p kc a c : Nat}
    (hv : RTreeValid S PNH PH rt val lo)
    (hk : kind = 0 ∨ (kind = 1 ∧ p < 52 ∧ kc < 7) ∨ (kind = 2 ∧ p < 52 ∧ kc < 7))
    (ha : a < 2 ^ 1024)
    (hlo : lo + (if kind = 0 then Q192 else if kind = 1 then PNH p kc else PH p kc) * a < 2 ^ 1024) :
    let w := if kind = 0 then Q192 else if kind = 1 then PNH p kc else PH p kc
    RTreeValid S PNH PH (addRTree rv kind p kc (Nat.add a (Nat.shiftLeft c 1024)) rt)
      (val + ((S rv false).1 * (w * a) + (S rv false).2 * (w * c))) (lo + w * a) := by
  set w := if kind = 0 then Q192 else if kind = 1 then PNH p kc else PH p kc
  have hac_land : Nat.land (Nat.add a (Nat.shiftLeft c 1024)) mask1024 = a := by
    rw [show mask1024 = Nat.sub (Nat.shiftLeft 1 1024) 1 from rfl, land_two_pow_sub_one,
        nat_add_eq, shiftLeft_eq_mul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  have hac_sr : Nat.shiftRight (Nat.add a (Nat.shiftLeft c 1024)) 1024 = c := by
    rw [shiftRight_eq_div, nat_add_eq, shiftLeft_eq_mul,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos 1024), Nat.div_eq_of_lt ha, Nat.zero_add]
  induction rt generalizing val lo with
  | nil =>
    obtain ⟨rfl, rfl⟩ := hv
    dsimp only
    rw [Nat.zero_add] at hlo ⊢
    rcases hk with rfl | ⟨rfl, hp, hkc⟩ | ⟨rfl, hp, hkc⟩
    · have hnd : addRTree rv 0 p kc (Nat.add a (Nat.shiftLeft c 1024)) .nil = .node rv a c .nil .nil .nil .nil :=
        congrArg₂ (fun x y => RTree.node rv x y .nil .nil .nil .nil) hac_land hac_sr
      rw [hnd]
      refine ⟨0, 0, 0, 0, Q192 * a, Q192 * c, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, trivial, trivial, ?_, by simp [w], by simp [w]⟩
      have hw : w = Q192 := rfl
      refine ⟨?_, hw ▸ hlo⟩
      change Nat.add (Nat.add (Nat.mul a Q192) (Nat.shiftLeft (Nat.mul c Q192) 1024)) (Nat.add 0 0) = Q192 * a + Q192 * c * 2 ^ 1024
      rw [nat_add_eq, nat_add_eq, nat_add_eq, nat_mul_eq, nat_mul_eq,
          shiftLeft_eq_mul, Nat.add_zero, Nat.mul_comm a Q192, Nat.mul_comm c Q192]
    · rw [addRTree_nil_1]
      refine ⟨0, 0, 0, 0, PNH p kc * a, PNH p kc * c, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
              addMTreePK_ok (t := .nil) hp hkc trivial, trivial, ?_, by simp [w], by simp [w]⟩
      have hw : w = PNH p kc := rfl
      rw [evalMTree_addMTreePK PNH (t := .nil) hp hkc trivial]
      refine ⟨?_, hw ▸ hlo⟩
      change Nat.add (Nat.add (Nat.mul 0 Q192) (Nat.shiftLeft (Nat.mul 0 Q192) 1024))
        (Nat.add (0 + PNH p kc * Nat.add a (Nat.shiftLeft c 1024)) 0) = PNH p kc * a + PNH p kc * c * 2 ^ 1024
      rw [nat_add_eq, nat_add_eq, nat_add_eq, nat_add_eq, nat_mul_eq,
          Nat.zero_mul, shiftLeft_eq_mul, shiftLeft_eq_mul, Nat.zero_mul,
          Nat.zero_add, Nat.zero_add, Nat.add_zero, Nat.mul_add, Nat.mul_assoc]
    · rw [addRTree_nil_2]
      refine ⟨0, 0, 0, 0, PH p kc * a, PH p kc * c, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
              trivial, addMTreePK_ok (t := .nil) hp hkc trivial, ?_, by simp [w], by simp [w]⟩
      have hw : w = PH p kc := rfl
      rw [evalMTree_addMTreePK PH (t := .nil) hp hkc trivial]
      refine ⟨?_, hw ▸ hlo⟩
      change Nat.add (Nat.add (Nat.mul 0 Q192) (Nat.shiftLeft (Nat.mul 0 Q192) 1024))
        (Nat.add 0 (0 + PH p kc * Nat.add a (Nat.shiftLeft c 1024))) = PH p kc * a + PH p kc * c * 2 ^ 1024
      rw [nat_add_eq, nat_add_eq, nat_add_eq, nat_add_eq, nat_mul_eq,
          Nat.zero_mul, shiftLeft_eq_mul, shiftLeft_eq_mul, Nat.zero_mul,
          Nat.zero_add, Nat.zero_add, Nat.zero_add, Nat.mul_add, Nat.mul_assoc]
  | node r a0 c0 psNH psH l rT ihl ihr =>
    obtain ⟨vl, ll, vr, lr, A, C, hvl, hvr, hokNH, hokH, hpk, rfl, rfl⟩ := hv
    dsimp only
    cases heq : Nat.beq rv r with
    | true =>
      have hr : rv = r := Nat.eq_of_beq_eq_true heq
      subst hr
      have hA_le : A ≤ ll + A + lr := Nat.le_trans (Nat.le_add_left A ll) (Nat.le_add_right _ lr)
      have hA_lt : A + w * a < 2 ^ 1024 := add_lt_of_le_lt hA_le hlo
      rcases hk with rfl | ⟨rfl, hp, hkc⟩ | ⟨rfl, hp, hkc⟩
      · have hw : w = Q192 := rfl
        have hnd : addRTree rv 0 p kc (Nat.add a (Nat.shiftLeft c 1024)) (.node rv a0 c0 psNH psH l rT) =
            .node rv (Nat.add a0 a) (Nat.add c0 c) psNH psH l rT :=
          (addRTree_node_eq_0 rv p kc _ a0 c0 psNH psH l rT).trans
            (congrArg₂ (fun x y => RTree.node rv (Nat.add a0 x) (Nat.add c0 y) psNH psH l rT) hac_land hac_sr)
        rw [hnd]
        refine ⟨vl, ll, vr, lr, A + Q192 * a, C + Q192 * c, hvl, hvr, hokNH, hokH, ?_, ?_, by rw [hw]; ac_rfl⟩
        · rcases hpk with ⟨hu, _⟩
          refine ⟨?_, hw ▸ hA_lt⟩
          have h1 : Nat.add (Nat.add (Nat.mul (Nat.add a0 a) Q192) (Nat.shiftLeft (Nat.mul (Nat.add c0 c) Q192) 1024))
              (Nat.add (evalMTree PNH psNH) (evalMTree PH psH)) =
              Nat.add (Nat.add (Nat.mul a0 Q192) (Nat.shiftLeft (Nat.mul c0 Q192) 1024))
              (Nat.add (evalMTree PNH psNH) (evalMTree PH psH)) + (Q192 * a + Q192 * c * 2 ^ 1024) := by
            simp only [nat_add_eq, nat_mul_eq, shiftLeft_eq_mul, Nat.add_mul]
            rw [Nat.mul_comm a Q192, Nat.mul_comm c Q192]
            generalize 2 ^ 1024 = B; generalize Q192 = Q; ac_rfl
          rw [h1, hu, Nat.add_mul]
          exact Nat.add_add_add_comm A (C * 2 ^ 1024) (Q192 * a) (Q192 * c * 2 ^ 1024)
        · rw [hw]; simp only [Nat.mul_add]; generalize Q192 = Q; ac_rfl
      · have hw : w = PNH p kc := rfl
        rw [addRTree_node_eq_1]
        refine ⟨vl, ll, vr, lr, A + PNH p kc * a, C + PNH p kc * c, hvl, hvr, addMTreePK_ok hp hkc hokNH, hokH, ?_, ?_, by rw [hw]; ac_rfl⟩
        · rw [evalMTree_addMTreePK PNH hp hkc hokNH]
          rcases hpk with ⟨hu, _⟩
          refine ⟨?_, hw ▸ hA_lt⟩
          have h1 : Nat.add (Nat.add (Nat.mul a0 Q192) (Nat.shiftLeft (Nat.mul c0 Q192) 1024))
              (Nat.add (evalMTree PNH psNH + PNH p kc * Nat.add a (Nat.shiftLeft c 1024)) (evalMTree PH psH)) =
              Nat.add (Nat.add (Nat.mul a0 Q192) (Nat.shiftLeft (Nat.mul c0 Q192) 1024))
              (Nat.add (evalMTree PNH psNH) (evalMTree PH psH)) + (PNH p kc * a + PNH p kc * c * 2 ^ 1024) := by
            simp only [nat_add_eq, shiftLeft_eq_mul, Nat.mul_add, Nat.mul_assoc]
            generalize 2 ^ 1024 = B; generalize Q192 = Q; ac_rfl
          rw [h1, hu, Nat.add_mul]
          exact Nat.add_add_add_comm A (C * 2 ^ 1024) (PNH p kc * a) (PNH p kc * c * 2 ^ 1024)
        · rw [hw]; simp only [Nat.mul_add]; ac_rfl
      · have hw : w = PH p kc := rfl
        rw [addRTree_node_eq_2]
        refine ⟨vl, ll, vr, lr, A + PH p kc * a, C + PH p kc * c, hvl, hvr, hokNH, addMTreePK_ok hp hkc hokH, ?_, ?_, by rw [hw]; ac_rfl⟩
        · rw [evalMTree_addMTreePK PH hp hkc hokH]
          rcases hpk with ⟨hu, _⟩
          refine ⟨?_, hw ▸ hA_lt⟩
          have h1 : Nat.add (Nat.add (Nat.mul a0 Q192) (Nat.shiftLeft (Nat.mul c0 Q192) 1024))
              (Nat.add (evalMTree PNH psNH) (evalMTree PH psH + PH p kc * Nat.add a (Nat.shiftLeft c 1024))) =
              Nat.add (Nat.add (Nat.mul a0 Q192) (Nat.shiftLeft (Nat.mul c0 Q192) 1024))
              (Nat.add (evalMTree PNH psNH) (evalMTree PH psH)) + (PH p kc * a + PH p kc * c * 2 ^ 1024) := by
            simp only [nat_add_eq, shiftLeft_eq_mul, Nat.mul_add, Nat.mul_assoc]
            generalize 2 ^ 1024 = B; generalize Q192 = Q; ac_rfl
          rw [h1, hu, Nat.add_mul]
          exact Nat.add_add_add_comm A (C * 2 ^ 1024) (PH p kc * a) (PH p kc * c * 2 ^ 1024)
        · rw [hw]; simp only [Nat.mul_add]; ac_rfl
    | false =>
      rw [addRTree_node_ne rv kind p kc _ r a0 c0 psNH psH l rT heq]
      cases Nat.blt rv r with
      | true =>
        dsimp only
        have hll : ll + w * a < 2 ^ 1024 := add_lt_of_le_lt (Nat.le_trans (Nat.le_add_right ll A) (Nat.le_add_right _ lr)) hlo
        refine ⟨vl + ((S rv false).1 * (w * a) + (S rv false).2 * (w * c)), ll + w * a, vr, lr, A, C,
                ihl hvl hll, hvr, hokNH, hokH, hpk, by ac_rfl, by ac_rfl⟩
      | false =>
        dsimp only
        have hlr : lr + w * a < 2 ^ 1024 := add_lt_of_le_lt (Nat.le_add_left lr _) hlo
        refine ⟨vl, ll, vr + ((S rv false).1 * (w * a) + (S rv false).2 * (w * c)), lr + w * a, A, C,
                hvl, ihr hvr hlr, hokNH, hokH, hpk, by ac_rfl, by ac_rfl⟩

def LTreeValid (S : Nat → Bool → Nat × Nat) (PNH PH : Nat → Nat → Nat) (V : Nat → Nat) :
    LTree → Nat → Nat → Prop
  | .nil, val, lo => val = 0 ∧ lo = 0
  | .node dk rs l rT, val, lo =>
    ∃ vl ll vr lr vrs lrs,
      LTreeValid S PNH PH V l vl ll ∧ LTreeValid S PNH PH V rT vr lr ∧
      RTreeValid S PNH PH rs vrs lrs ∧
      val = vl + vrs * V dk + vr ∧
      lo = ll + lrs + lr

def evalLGroupSpec (S : Nat → Bool → Nat × Nat) (PNH PH : Nat → Nat → Nat) (V : Nat → Nat) (lg : LGroup) : Nat :=
  LGroup.rec
    0
    (fun dk rs _ rec => Nat.add (Nat.mul (dotRSpecSpec S PNH PH rs) (V dk)) rec)
    lg

theorem flattenLTreeAux_node (dk : Nat) (rs : RTree) (l rT : LTree) (acc : LGroup) :
    flattenLTreeAux (.node dk rs l rT) acc =
      flattenLTreeAux l (.cons dk (flattenRTreeAux rs .nil) (flattenLTreeAux rT acc)) := rfl

theorem evalLGroupSpec_cons (S : Nat → Bool → Nat × Nat) (PNH PH : Nat → Nat → Nat) (V : Nat → Nat)
    (dk : Nat) (rs : RSpec) (rest : LGroup) :
    evalLGroupSpec S PNH PH V (.cons dk rs rest) =
      Nat.add (Nat.mul (dotRSpecSpec S PNH PH rs) (V dk)) (evalLGroupSpec S PNH PH V rest) := rfl

theorem addLTree_nil (dk rv kind p kc ac : Nat) :
    addLTree dk rv kind p kc ac .nil =
      .node dk (addRTree rv kind p kc ac .nil) .nil .nil := rfl

theorem addLTree_node (dk rv kind p kc ac k : Nat) (rs : RTree) (l rT : LTree) :
    addLTree dk rv kind p kc ac (.node k rs l rT) =
      Bool.rec
        (Bool.rec (.node k rs l (addLTree dk rv kind p kc ac rT))
                  (.node k rs (addLTree dk rv kind p kc ac l) rT) (Nat.blt dk k))
        (.node k (addRTree rv kind p kc ac rs) l rT)
        (Nat.beq dk k) := rfl

theorem evalLGroupSpec_flattenLTreeAux (S : Nat → Bool → Nat × Nat) (PNH PH : Nat → Nat → Nat) (V : Nat → Nat)
    {lt : LTree} {val lo : Nat} (hv : LTreeValid S PNH PH V lt val lo) (acc : LGroup) :
    evalLGroupSpec S PNH PH V (flattenLTreeAux lt acc) = val + evalLGroupSpec S PNH PH V acc := by
  induction lt generalizing val lo acc with
  | nil => obtain ⟨rfl, rfl⟩ := hv; simp [flattenLTreeAux]
  | node dk rs l rT ihl ihr =>
    obtain ⟨vl, ll, vr, lr, vrs, lrs, hvl, hvr, hvrs, rfl, _⟩ := hv
    rw [flattenLTreeAux_node, ihl hvl, evalLGroupSpec_cons,
        dotRSpecSpec_flattenRTreeAux S PNH PH hvrs .nil, ihr hvr]
    simp only [nat_add_eq, nat_mul_eq, dotRSpecSpec, Nat.add_zero]; ac_rfl

theorem LTreeValid_addLTree (S : Nat → Bool → Nat × Nat) (PNH PH : Nat → Nat → Nat) (V : Nat → Nat)
    {lt : LTree} {val lo dk rv kind p kc a c : Nat}
    (hv : LTreeValid S PNH PH V lt val lo)
    (hk : kind = 0 ∨ (kind = 1 ∧ p < 52 ∧ kc < 7) ∨ (kind = 2 ∧ p < 52 ∧ kc < 7))
    (ha : a < 2 ^ 1024)
    (hlo : lo + (if kind = 0 then Q192 else if kind = 1 then PNH p kc else PH p kc) * a < 2 ^ 1024) :
    let w := if kind = 0 then Q192 else if kind = 1 then PNH p kc else PH p kc
    LTreeValid S PNH PH V (addLTree dk rv kind p kc (Nat.add a (Nat.shiftLeft c 1024)) lt)
      (val + ((S rv false).1 * (w * a) + (S rv false).2 * (w * c)) * V dk) (lo + w * a) := by
  set w := if kind = 0 then Q192 else if kind = 1 then PNH p kc else PH p kc
  induction lt generalizing val lo with
  | nil =>
    obtain ⟨rfl, rfl⟩ := hv
    dsimp only
    rw [Nat.zero_add] at hlo ⊢
    rw [addLTree_nil]
    have hrs := RTreeValid_addRTree S PNH PH (rt := .nil) (rv := rv) (c := c) ⟨rfl, rfl⟩ hk ha (by rw [Nat.zero_add]; exact hlo)
    simp only [Nat.zero_add] at hrs
    exact ⟨0, 0, 0, 0, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hrs, by simp [w], by simp [w]⟩
  | node k rs l rT ihl ihr =>
    obtain ⟨vl, ll, vr, lr, vrs, lrs, hvl, hvr, hvrs, rfl, rfl⟩ := hv
    dsimp only
    rw [addLTree_node]
    cases heq : Nat.beq dk k with
    | true =>
      dsimp only
      have hdk : dk = k := Nat.eq_of_beq_eq_true heq
      subst hdk
      have hlrs : lrs + w * a < 2 ^ 1024 := add_lt_of_le_lt (Nat.le_trans (Nat.le_add_left lrs ll) (Nat.le_add_right _ lr)) hlo
      have hrs' := RTreeValid_addRTree S PNH PH (rv := rv) (c := c) hvrs hk ha hlrs
      refine ⟨vl, ll, vr, lr, vrs + ((S rv false).1 * (w * a) + (S rv false).2 * (w * c)), lrs + w * a,
              hvl, hvr, hrs', ?_, by ac_rfl⟩
      simp only [Nat.add_mul]; ac_rfl
    | false =>
      dsimp only
      cases Nat.blt dk k with
      | true =>
        dsimp only
        have hll : ll + w * a < 2 ^ 1024 := add_lt_of_le_lt (Nat.le_trans (Nat.le_add_right ll lrs) (Nat.le_add_right _ lr)) hlo
        refine ⟨vl + ((S rv false).1 * (w * a) + (S rv false).2 * (w * c)) * V dk, ll + w * a, vr, lr, vrs, lrs,
                ihl hvl hll, hvr, hvrs, by ac_rfl, by ac_rfl⟩
      | false =>
        dsimp only
        have hlr : lr + w * a < 2 ^ 1024 := add_lt_of_le_lt (Nat.le_add_left lr _) hlo
        refine ⟨vl, ll, vr + ((S rv false).1 * (w * a) + (S rv false).2 * (w * c)) * V dk, lr + w * a, vrs, lrs,
                hvl, ihr hvr hlr, hvrs, by ac_rfl, by ac_rfl⟩

def evalDWList (V : Nat → Nat) : DWList → Nat
  | .nil => 0
  | .cons d w r => w * V d + evalDWList V r

theorem evalWChunk_dwToWChunk (bits : Nat) (rY : Tab Nat) (d_inc : Bool) (pi : Nat) (l : DWList) :
    evalWChunk bits rY d_inc pi (dwToWChunk l) = evalDWList (eVecDK bits rY d_inc pi) l := by
  match l with
  | .nil => rfl
  | .cons _ _ .nil => simp [dwToWChunk, evalWChunk, evalDWList]
  | .cons _ _ (.cons _ _ .nil) => simp [dwToWChunk, evalWChunk, evalDWList]
  | .cons _ _ (.cons _ _ (.cons _ _ .nil)) => simp [dwToWChunk, evalWChunk, evalDWList]
  | .cons d0 w0 (.cons d1 w1 (.cons d2 w2 (.cons d3 w3 r))) =>
    change Nat.add (Nat.mul w0 (eVecDK bits rY d_inc pi d0))
      (Nat.add (Nat.mul w1 (eVecDK bits rY d_inc pi d1))
      (Nat.add (Nat.mul w2 (eVecDK bits rY d_inc pi d2))
      (Nat.add (Nat.mul w3 (eVecDK bits rY d_inc pi d3)) (evalWChunk bits rY d_inc pi (dwToWChunk r))))) = _
    rw [evalWChunk_dwToWChunk bits rY d_inc pi r]; rfl

theorem dotRSpecK0_cons (q : Stage) (z i_row : Nat) (late : Bool) (ugs y7 : Nat) (hd : Bool)
    (r ac0 : Nat) (bNH bH : BChunk) (rest : RSpec) :
    dotRSpecK0 q z i_row late ugs y7 hd (.cons r ac0 bNH bH rest) =
      bindN (Nat.add (evalLocalNH q z y7 ac0 bNH) (evalBChunkHead q z y7 hd bH)) fun ac =>
        Nat.add (Bool.rec (dotStockAC (eStockPair q z i_row late ugs r false) ac) 0 (Nat.beq ac 0))
          (dotRSpecK0 q z i_row late ugs y7 hd rest) := rfl

theorem dotRSpecK0_eq_spec (q : Stage) (z i_row : Nat) (late : Bool) (ugs y7 : Nat) (hd : Bool) (rs : RSpec) :
    dotRSpecK0 q z i_row late ugs y7 hd rs =
      dotRSpecSpec (eStockPair q z i_row late ugs)
        (fun p kc => priceAtIdx q z p (Nat.add y7 kc))
        (fun p kc => if hd then priceAtIdx q z (Nat.add p 3) (Nat.add y7 kc)
                     else priceAtIdx q z p (Nat.add y7 kc)) rs := by
  induction rs with
  | nil => rfl
  | cons r ac0 bNH bH rest ih =>
    rw [dotRSpecK0_cons, dotRSpecSpec_cons, bindN_eq, ih, evalLocalNH, evalBChunkNH_eq_spec, evalBChunkHead_eq_spec]

theorem dotRSpecGroup_cons (q : Stage) (z : Nat) (late d_inc : Bool) (i_row m cls : Nat)
    (r ac0 : Nat) (bNH bH : BChunk) (rest : RSpec) :
    dotRSpecGroup q z late d_inc i_row m cls (.cons r ac0 bNH bH rest) =
      bindN (Nat.add ac0 (Nat.add (gEvalBChunk q z late d_inc i_row m cls 7 bNH)
                                  (gEvalBChunk q z late d_inc i_row m cls 7 bH))) fun ac =>
        Nat.add (Bool.rec (dotStockAC (gStockPair q z late i_row m cls r false) ac) 0 (Nat.beq ac 0))
          (dotRSpecGroup q z late d_inc i_row m cls rest) := rfl

theorem dotRSpecGroup_eq_spec (q : Stage) (z : Nat) (late d_inc : Bool) (i_row m cls : Nat) (rs : RSpec) :
    dotRSpecGroup q z late d_inc i_row m cls rs =
      dotRSpecSpec (gStockPair q z late i_row m cls)
        (fun p kc => gPrice q z late d_inc i_row m cls p 7 kc)
        (fun p kc => gPrice q z late d_inc i_row m cls p 7 kc) rs := by
  induction rs with
  | nil => rfl
  | cons r ac0 bNH bH rest ih =>
    rw [dotRSpecGroup_cons, dotRSpecSpec_cons, bindN_eq, ih, gEvalBChunk_eq_spec, gEvalBChunk_eq_spec]
    have hassoc : ∀ a b c : Nat, Nat.add a (Nat.add b c) = Nat.add (Nat.add a b) c := fun a b c => (Nat.add_assoc a b c).symm
    rw [hassoc]

theorem evalLGroupToDW_cons (q : Stage) (z i_row : Nat) (late : Bool) (ugs y7 : Nat) (hd : Bool)
    (dk : Nat) (rs : RSpec) (rest : LGroup) :
    evalLGroupToDW q z i_row late ugs y7 hd (.cons dk rs rest) =
      bindN (dotRSpecK0 q z i_row late ugs y7 hd rs) fun w =>
        Bool.rec (.cons dk w (evalLGroupToDW q z i_row late ugs y7 hd rest))
                 (evalLGroupToDW q z i_row late ugs y7 hd rest) (Nat.beq w 0) := rfl

theorem evalDWList_evalLGroupToDW (q : Stage) (z bits : Nat) (rY : Tab Nat)
    (late d_inc : Bool) (i_row ugs y7 pi : Nat) (hd : Bool) (lg : LGroup) :
    evalDWList (eVecDK bits rY d_inc pi) (evalLGroupToDW q z i_row late ugs y7 hd lg) =
      evalLGroupSpec (eStockPair q z i_row late ugs)
        (fun p kc => priceAtIdx q z p (Nat.add y7 kc))
        (fun p kc => if hd then priceAtIdx q z (Nat.add p 3) (Nat.add y7 kc)
                     else priceAtIdx q z p (Nat.add y7 kc))
        (eVecDK bits rY d_inc pi) lg := by
  induction lg with
  | nil => rfl
  | cons dk rs rest ih =>
    rw [evalLGroupToDW_cons, evalLGroupSpec_cons, bindN_eq, bool_rec_eq, dotRSpecK0_eq_spec]
    by_cases h0 : Nat.beq (dotRSpecSpec (eStockPair q z i_row late ugs)
        (fun p kc => priceAtIdx q z p (Nat.add y7 kc))
        (fun p kc => if hd then priceAtIdx q z (Nat.add p 3) (Nat.add y7 kc)
                     else priceAtIdx q z p (Nat.add y7 kc)) rs) 0 = true
    · rw [if_pos h0, ih, Nat.eq_of_beq_eq_true h0]; simp
    · rw [if_neg h0]; change _ * _ + evalDWList _ _ = _; rw [ih]; rfl

theorem evalGroupLGroup_cons (q : Stage) (z bits : Nat) (rY : Tab Nat)
    (late d_inc : Bool) (i_row m cls dk : Nat) (rs : RSpec) (rest : LGroup) :
    evalGroupLGroup q z bits rY late d_inc i_row m cls (.cons dk rs rest) =
      bindN (dotRSpecGroup q z late d_inc i_row m cls rs) fun wf =>
        Nat.add (Bool.rec (Nat.mul wf (gVecDK bits rY d_inc m cls dk)) 0 (Nat.beq wf 0))
          (evalGroupLGroup q z bits rY late d_inc i_row m cls rest) := rfl

theorem evalGroupLGroup_eq_spec (q : Stage) (z bits : Nat) (rY : Tab Nat)
    (late d_inc : Bool) (i_row m cls : Nat) (lg : LGroup) :
    evalGroupLGroup q z bits rY late d_inc i_row m cls lg =
      evalLGroupSpec (gStockPair q z late i_row m cls)
        (fun p kc => gPrice q z late d_inc i_row m cls p 7 kc)
        (fun p kc => gPrice q z late d_inc i_row m cls p 7 kc)
        (gVecDK bits rY d_inc m cls) lg := by
  induction lg with
  | nil => rfl
  | cons dk rs rest ih =>
    rw [evalGroupLGroup_cons, evalLGroupSpec_cons, bindN_eq, ih, dotRSpecGroup_eq_spec, bool_rec_eq]
    split
    · next h0 => rw [Nat.eq_of_beq_eq_true h0]; simp
    · rfl

-- 8.2 `scanBlockSplit8` / `blockSplit` ↔ `unpackBlock (blockWord w n k)`

theorem checkEntryNK_spec {n k x : Nat} (hn : n < 8) (hk : k < 8)
    (h : checkEntryNK (Nat.add n (Nat.shiftLeft k 3)) (Nat.add n k) x = true) :
    (decodeProfile x).n = n ∧ (decodeProfile x).k = k ∧ (decodeProfile x).i ≤ n + k := by
  unfold checkEntryNK at h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h
  have hnk := Nat.eq_of_beq_eq_true h1
  have hi := Nat.le_of_ble_eq_true h2
  rw [show Nat.land x 63 = x % 64 from land_pow_lit (n := 6) rfl, nat_add_eq, shiftLeft_eq_mul] at hnk
  unfold decodeProfile; dsimp only
  rw [show Nat.land x 7 = x % 8 from land_pow_lit (n := 3) rfl,
      show Nat.land (Nat.shiftRight x 3) 7 = (x / 8) % 8 from by rw [shiftRight_eq_div]; exact land_pow_lit (n := 3) rfl]
  refine ⟨by omega, by omega, hi⟩

theorem decodeProfile_land_mod {x M : Nat} (hM : 192 ≤ M) :
    decodeProfile (Nat.land x (Nat.sub (Nat.shiftLeft 1 M) 1)) = decodeProfile x := by
  have hsub : ∀ s w, s + w ≤ 192 →
      Nat.land (Nat.shiftRight (Nat.land x (Nat.sub (Nat.shiftLeft 1 M) 1)) s) (Nat.sub (Nat.shiftLeft 1 w) 1) =
        Nat.land (Nat.shiftRight x s) (Nat.sub (Nat.shiftLeft 1 w) 1) := by
    intro s w hsw
    rw [land_two_pow_sub_one, land_two_pow_sub_one, land_two_pow_sub_one, shiftRight_eq_div, shiftRight_eq_div]
    have h1 : 2 ^ M = 2 ^ (M - s) * 2 ^ s := by rw [← Nat.pow_add]; congr 1; omega
    have h2 : 2 ^ (M - s) = 2 ^ w * 2 ^ (M - s - w) := by rw [← Nat.pow_add]; congr 1; omega
    rw [h1, Nat.mod_mul_left_div_self, h2, Nat.mod_mul_right_mod]
  have h0 : ∀ w, w ≤ 192 → Nat.land (Nat.land x (Nat.sub (Nat.shiftLeft 1 M) 1)) (Nat.sub (Nat.shiftLeft 1 w) 1) =
      Nat.land x (Nat.sub (Nat.shiftLeft 1 w) 1) := fun w hw => by
    have := hsub 0 w (by omega)
    simpa only [shiftRight_eq_div, Nat.pow_zero, Nat.div_one] using this
  have hm80 : m80Mask = Nat.sub (Nat.shiftLeft 1 80) 1 := by decide +kernel
  unfold decodeProfile; congr 1
  · exact h0 3 (by decide)
  · exact hsub 3 3 (by decide)
  · exact hsub 6 3 (by decide)
  · congr 1; exact hsub 9 1 (by decide)
  · congr 1; exact hsub 10 1 (by decide)
  · exact hsub 11 2 (by decide)
  · exact hsub 13 6 (by decide)
  · rw [hm80]; exact hsub 19 80 (by decide)
  · rw [hm80]; exact hsub 99 80 (by decide)

theorem checkEntryNK_land_mod {nk s x M : Nat} (hM : 192 ≤ M) :
    checkEntryNK nk s (Nat.land x (Nat.sub (Nat.shiftLeft 1 M) 1)) = checkEntryNK nk s x := by
  have hsub : ∀ sh w, sh + w ≤ 192 →
      Nat.land (Nat.shiftRight (Nat.land x (Nat.sub (Nat.shiftLeft 1 M) 1)) sh) (Nat.sub (Nat.shiftLeft 1 w) 1) =
        Nat.land (Nat.shiftRight x sh) (Nat.sub (Nat.shiftLeft 1 w) 1) := by
    intro sh w hsw
    rw [land_two_pow_sub_one, land_two_pow_sub_one, land_two_pow_sub_one, shiftRight_eq_div, shiftRight_eq_div]
    have h1 : 2 ^ M = 2 ^ (M - sh) * 2 ^ sh := by rw [← Nat.pow_add]; congr 1; omega
    have h2 : 2 ^ (M - sh) = 2 ^ w * 2 ^ (M - sh - w) := by rw [← Nat.pow_add]; congr 1; omega
    rw [h1, Nat.mod_mul_left_div_self, h2, Nat.mod_mul_right_mod]
  unfold checkEntryNK
  have h6 := hsub 0 6 (by decide)
  simp only [shiftRight_eq_div, Nat.pow_zero, Nat.div_one] at h6
  have h63 : Nat.sub (Nat.shiftLeft 1 6) 1 = 63 := rfl
  have h7 : Nat.sub (Nat.shiftLeft 1 3) 1 = 7 := rfl
  rw [← h63, ← h7, h6, hsub 6 3 (by decide)]

theorem checkEntryNK_shift_land1536 {nk s p j : Nat} (hj : j < 8) :
    checkEntryNK nk s (Nat.shiftRight (Nat.land p mask1536) (192 * j)) =
      checkEntryNK nk s (Nat.shiftRight p (192 * j)) := by
  have hsub : ∀ sh w, sh + w ≤ 192 →
      Nat.land (Nat.shiftRight (Nat.shiftRight (Nat.land p mask1536) (192 * j)) sh) (Nat.sub (Nat.shiftLeft 1 w) 1) =
        Nat.land (Nat.shiftRight (Nat.shiftRight p (192 * j)) sh) (Nat.sub (Nat.shiftLeft 1 w) 1) := by
    intro sh w hsw
    rw [shift_shift, shift_shift, show mask1536 = Nat.sub (Nat.shiftLeft 1 1536) 1 from rfl,
        land_two_pow_sub_one, land_two_pow_sub_one, land_two_pow_sub_one, shiftRight_eq_div, shiftRight_eq_div]
    have h1 : 2 ^ 1536 = 2 ^ (1536 - (192 * j + sh)) * 2 ^ (192 * j + sh) := by rw [← Nat.pow_add]; congr 1; omega
    have h2 : 2 ^ (1536 - (192 * j + sh)) = 2 ^ w * 2 ^ (1536 - (192 * j + sh) - w) := by rw [← Nat.pow_add]; congr 1; omega
    rw [h1, Nat.mod_mul_left_div_self, h2, Nat.mod_mul_right_mod]
  have hsr0 : ∀ x, Nat.shiftRight x 0 = x := fun x => by rw [shiftRight_eq_div, Nat.pow_zero, Nat.div_one]
  have h6 : Nat.land (Nat.shiftRight (Nat.land p mask1536) (192 * j)) 63 =
            Nat.land (Nat.shiftRight p (192 * j)) 63 := by
    have := hsub 0 6 (by decide); rw [hsr0, hsr0] at this; exact this
  have h7 : Nat.land (Nat.shiftRight (Nat.shiftRight (Nat.land p mask1536) (192 * j)) 6) 7 =
            Nat.land (Nat.shiftRight (Nat.shiftRight p (192 * j)) 6) 7 := hsub 6 3 (by decide)
  unfold checkEntryNK; rw [h6, h7]

theorem pushSplitIfMatch_shift_land1536 {rk ns d dm p j : Nat} (hj : j < 8) (bs : BlockSplit) :
    pushSplitIfMatch rk ns d dm (Nat.shiftRight (Nat.land p mask1536) (192 * j)) bs =
      pushSplitIfMatch rk ns d dm (Nat.shiftRight p (192 * j)) bs := by
  have hsub : ∀ sh w, sh + w ≤ 192 →
      Nat.land (Nat.shiftRight (Nat.shiftRight (Nat.land p mask1536) (192 * j)) sh) (Nat.sub (Nat.shiftLeft 1 w) 1) =
        Nat.land (Nat.shiftRight (Nat.shiftRight p (192 * j)) sh) (Nat.sub (Nat.shiftLeft 1 w) 1) := by
    intro sh w hsw
    rw [shift_shift, shift_shift, show mask1536 = Nat.sub (Nat.shiftLeft 1 1536) 1 from rfl,
        land_two_pow_sub_one, land_two_pow_sub_one, land_two_pow_sub_one, shiftRight_eq_div, shiftRight_eq_div]
    have h1 : 2 ^ 1536 = 2 ^ (1536 - (192 * j + sh)) * 2 ^ (192 * j + sh) := by rw [← Nat.pow_add]; congr 1; omega
    have h2 : 2 ^ (1536 - (192 * j + sh)) = 2 ^ w * 2 ^ (1536 - (192 * j + sh) - w) := by rw [← Nat.pow_add]; congr 1; omega
    rw [h1, Nat.mod_mul_left_div_self, h2, Nat.mod_mul_right_mod]
  have h6_4 : Nat.land (Nat.shiftRight (Nat.shiftRight (Nat.land p mask1536) (192 * j)) 6) 15 =
              Nat.land (Nat.shiftRight (Nat.shiftRight p (192 * j)) 6) 15 := hsub 6 4 (by decide)
  have h13_6 : Nat.land (Nat.shiftRight (Nat.shiftRight (Nat.land p mask1536) (192 * j)) 13) 63 =
               Nat.land (Nat.shiftRight (Nat.shiftRight p (192 * j)) 13) 63 := hsub 13 6 (by decide)
  have h19_80 : Nat.land (Nat.shiftRight (Nat.shiftRight (Nat.land p mask1536) (192 * j)) 19) mask80 =
                Nat.land (Nat.shiftRight (Nat.shiftRight p (192 * j)) 19) mask80 := hsub 19 80 (by decide)
  have h99_80 : Nat.land (Nat.shiftRight (Nat.shiftRight (Nat.land p mask1536) (192 * j)) 99) mask80 =
                Nat.land (Nat.shiftRight (Nat.shiftRight p (192 * j)) 99) mask80 := hsub 99 80 (by decide)
  have h10_1 : Nat.land (Nat.shiftRight (Nat.shiftRight (Nat.land p mask1536) (192 * j)) 10) 1 =
               Nat.land (Nat.shiftRight (Nat.shiftRight p (192 * j)) 10) 1 := hsub 10 1 (by decide)
  unfold pushSplitIfMatch; rw [h6_4, h13_6, h19_80, h99_80, h10_1]

theorem unpackCatalogAux_add8 (m192 n p : Nat) :
    unpackCatalogAux m192 (n + 8) p =
      decodeProfile (Nat.land p m192) ::
      decodeProfile (Nat.land (Nat.shiftRight p 192) m192) ::
      decodeProfile (Nat.land (Nat.shiftRight p 384) m192) ::
      decodeProfile (Nat.land (Nat.shiftRight p 576) m192) ::
      decodeProfile (Nat.land (Nat.shiftRight p 768) m192) ::
      decodeProfile (Nat.land (Nat.shiftRight p 960) m192) ::
      decodeProfile (Nat.land (Nat.shiftRight p 1152) m192) ::
      decodeProfile (Nat.land (Nat.shiftRight p 1344) m192) ::
      unpackCatalogAux m192 n (Nat.shiftRight p 1536) := by
  simp only [unpackCatalogAux, bindN_eq, shift_shift]

theorem unpackCatalogAux_length (m192 n p : Nat) :
    (unpackCatalogAux m192 n p).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => unfold unpackCatalogAux; rw [bindN_eq]; simp [ih]

theorem checkBlockNK_spec {n k wd : Nat} (hn : n < 8) (hk : k < 8)
    (h : checkBlockNK n k wd = true) :
    (unpackBlock wd).length < 2048 ∧
    ∀ g ∈ unpackBlock wd, g.n = n ∧ g.k = k ∧ g.i ≤ n + k := by
  unfold checkBlockNK at h
  obtain ⟨hlen, hbody⟩ := Bool.and_eq_true _ _ |>.mp h
  have hlen_lt : Nat.land wd 65535 < 2048 := Nat.blt_eq.mp hlen
  unfold unpackBlock unpackCatalog; rw [bindN_eq]
  refine ⟨by rw [unpackCatalogAux_length]; exact hlen_lt, ?_⟩
  set nk := Nat.add n (Nat.shiftLeft k 3)
  set s := Nat.add n k
  have hdivmod : Nat.shiftRight (Nat.land wd 65535) 3 * 8 + Nat.land (Nat.land wd 65535) 7 = Nat.land wd 65535 := by
    rw [shiftRight_eq_div, show Nat.land (Nat.land wd 65535) 7 = Nat.land wd 65535 % 8 from land_pow_lit (n := 3) rfl]
    omega
  rw [← hdivmod]
  have hloop : ∀ q r p,
      Nat.rec (motive := fun _ => Nat → Bool)
        (fun p => Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
          (fun _ ih pk => checkEntryNK nk s pk && ih (Nat.shiftRight pk 192)) r p)
        (fun _ ih p => bindN (Nat.land p mask1536) fun ch => checkChunk8NK nk s ch && ih (Nat.shiftRight p 1536))
        q p = true →
      ∀ g ∈ unpackCatalogAux (Nat.sub (Nat.shiftLeft 1 192) 1) (q * 8 + r) p,
        g.n = n ∧ g.k = k ∧ g.i ≤ n + k := by
    intro q
    induction q with
    | zero =>
      intro r; rw [Nat.zero_mul, Nat.zero_add]
      induction r with
      | zero => intro p _ g hg; cases hg
      | succ r ihr =>
        intro p hpr g hg
        dsimp only at hpr
        obtain ⟨h0, ht⟩ := Bool.and_eq_true _ _ |>.mp hpr
        unfold unpackCatalogAux at hg; rw [bindN_eq] at hg
        rcases List.mem_cons.mp hg with rfl | hmem
        · rw [decodeProfile_land_mod (by decide)]; exact checkEntryNK_spec hn hk h0
        · exact ihr _ ht g hmem
    | succ q ihq =>
      intro r p hqp g hg
      dsimp only at hqp
      rw [bindN_eq] at hqp
      obtain ⟨hc8, hrest⟩ := Bool.and_eq_true _ _ |>.mp hqp
      rw [show (q + 1) * 8 + r = (q * 8 + r) + 8 by omega, unpackCatalogAux_add8] at hg
      unfold checkChunk8NK at hc8
      simp only [Bool.and_eq_true] at hc8
      obtain ⟨⟨⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩ := hc8
      have he0 : checkEntryNK nk s p = true := by
        have := checkEntryNK_shift_land1536 (nk := nk) (s := s) (p := p) (j := 0) (by decide)
        simp only [Nat.mul_zero, shiftRight_eq_div, Nat.pow_zero, Nat.div_one] at this; exact this ▸ e0
      have he1 : checkEntryNK nk s (Nat.shiftRight p 192) = true :=
        (checkEntryNK_shift_land1536 (nk := nk) (s := s) (p := p) (j := 1) (by decide)) ▸ e1
      have he2 : checkEntryNK nk s (Nat.shiftRight p 384) = true :=
        (checkEntryNK_shift_land1536 (nk := nk) (s := s) (p := p) (j := 2) (by decide)) ▸ e2
      have he3 : checkEntryNK nk s (Nat.shiftRight p 576) = true :=
        (checkEntryNK_shift_land1536 (nk := nk) (s := s) (p := p) (j := 3) (by decide)) ▸ e3
      have he4 : checkEntryNK nk s (Nat.shiftRight p 768) = true :=
        (checkEntryNK_shift_land1536 (nk := nk) (s := s) (p := p) (j := 4) (by decide)) ▸ e4
      have he5 : checkEntryNK nk s (Nat.shiftRight p 960) = true :=
        (checkEntryNK_shift_land1536 (nk := nk) (s := s) (p := p) (j := 5) (by decide)) ▸ e5
      have he6 : checkEntryNK nk s (Nat.shiftRight p 1152) = true :=
        (checkEntryNK_shift_land1536 (nk := nk) (s := s) (p := p) (j := 6) (by decide)) ▸ e6
      have he7 : checkEntryNK nk s (Nat.shiftRight p 1344) = true :=
        (checkEntryNK_shift_land1536 (nk := nk) (s := s) (p := p) (j := 7) (by decide)) ▸ e7
      simp only [List.mem_cons] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hmem
      · rw [decodeProfile_land_mod (by decide)]; exact checkEntryNK_spec hn hk he0
      · rw [decodeProfile_land_mod (by decide)]; exact checkEntryNK_spec hn hk he1
      · rw [decodeProfile_land_mod (by decide)]; exact checkEntryNK_spec hn hk he2
      · rw [decodeProfile_land_mod (by decide)]; exact checkEntryNK_spec hn hk he3
      · rw [decodeProfile_land_mod (by decide)]; exact checkEntryNK_spec hn hk he4
      · rw [decodeProfile_land_mod (by decide)]; exact checkEntryNK_spec hn hk he5
      · rw [decodeProfile_land_mod (by decide)]; exact checkEntryNK_spec hn hk he6
      · rw [decodeProfile_land_mod (by decide)]; exact checkEntryNK_spec hn hk he7
      · exact ihq r _ hrest g hmem
  exact hloop _ _ _ hbody

theorem listNth_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) :
    listNth xs i ∈ xs := by
  induction xs generalizing i with
  | nil => cases hi
  | cons x xs ih =>
    cases i with
    | zero => simp [listNth]
    | succ i => simp only [listNth, List.mem_cons]; exact Or.inr (ih (by simp at hi; omega))

theorem blockWord_mem_gridCatalog (w : Kind) {n k : Nat} (hnk : n + k ≤ 6)
    {g : GridProfile} (hg : g ∈ unpackBlock (blockWord w n k)) : g ∈ gridCatalog w := by
  have hlen : (gridCatalogWords w).length = 28 := by cases w <;> rfl
  have hidx : blockIdx n k < 28 := by
    have hn6 : n ≤ 6 := by omega
    interval_cases n <;> (unfold blockIdx; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]; omega)
  exact List.mem_flatMap.mpr ⟨blockWord w n k, listNth_mem (hlen ▸ hidx), hg⟩

theorem blockWord_specs (w : Kind) {n k : Nat} (hnk : n + k ≤ 6) :
    (unpackBlock (blockWord w n k)).length < 2048 ∧
    ∀ g ∈ unpackBlock (blockWord w n k),
      g.n = n ∧ g.k = k ∧ g.i ≤ n + k ∧ g.hitsIdx < 52 ∧ (hitTab.get g.hitsIdx).length ≤ 7 ∧ g.base < 2 ^ 80 := by
  have hw_mem : w ∈ ([Kind.last, Kind.shortStart, Kind.middle, Kind.late] : List Kind) := by
    cases w <;> simp
  have h1 := List.all_eq_true.mp blockWord_check w hw_mem
  have h2 := List.all_eq_true.mp h1 n (List.mem_range.mpr (by omega))
  have h3 := List.all_eq_true.mp h2 k (List.mem_range.mpr (by omega))
  obtain ⟨hlen, hnk_i⟩ := checkBlockNK_spec (by omega) (by omega) h3
  refine ⟨hlen, fun g hg => ?_⟩
  obtain ⟨hn', hk', hi'⟩ := hnk_i g hg
  have hp52 : g.hitsIdx < 52 := (gridCatalog_bounds w g (blockWord_mem_gridCatalog w hnk hg)).1
  have hlen7 : (hitTab.get g.hitsIdx).length ≤ 7 := by
    rw [← hitLenPacked_eq hp52, show Nat.land _ 7 = _ % 8 from land_pow_lit (n := 3) rfl]
    have := Nat.mod_lt (Nat.shiftRight hitLenPacked (Nat.mul g.hitsIdx 3)) (by decide : 0 < 8); omega
  have hbase : g.base < 2 ^ 80 := by
    unfold unpackBlock unpackCatalog at hg; rw [bindN_eq] at hg
    have haux : ∀ m192 len pk, ∀ g' ∈ unpackCatalogAux m192 len pk, g'.base < 2 ^ 80 := by
      intro m192 len; induction len with
      | zero => intro _ _ h; cases h
      | succ len ih =>
        intro pk g' hg'; unfold unpackCatalogAux at hg'; rw [bindN_eq] at hg'
        rcases List.mem_cons.mp hg' with rfl | hmem
        · unfold decodeProfile; dsimp only
          rw [show m80Mask = Nat.sub (Nat.shiftLeft 1 80) 1 by decide +kernel, land_two_pow_sub_one]
          exact Nat.mod_lt _ (Nat.two_pow_pos 80)
        · exact ih _ g' hmem
    exact haux _ _ _ g hg
  exact ⟨hn', hk', hi', hp52, hlen7, hbase⟩

theorem list28_ctotal {α : Type}
    (w00 w01 w02 w03 w04 w05 w06 w10 w11 w12 w13 w14 w15 w20 w21 w22 w23 w24 w30 w31 w32 w33 w40 w41 w42 w50 w51 w60 : Nat)
    (h : Nat → List α) (f : α → Nat) :
    let ws := [w00, w01, w02, w03, w04, w05, w06, w10, w11, w12, w13, w14, w15,
               w20, w21, w22, w23, w24, w30, w31, w32, w33, w40, w41, w42, w50, w51, w60]
    ctotal (ws.flatMap h) f =
      foldBlocksS 0 (fun n k acc => ctotal (h (listNth ws (blockIdx n k))) f + acc)
      (foldBlocksS 1 (fun n k acc => ctotal (h (listNth ws (blockIdx n k))) f + acc)
      (foldBlocksS 2 (fun n k acc => ctotal (h (listNth ws (blockIdx n k))) f + acc)
      (foldBlocksS 3 (fun n k acc => ctotal (h (listNth ws (blockIdx n k))) f + acc)
      (foldBlocksS 4 (fun n k acc => ctotal (h (listNth ws (blockIdx n k))) f + acc)
      (foldBlocksS 5 (fun n k acc => ctotal (h (listNth ws (blockIdx n k))) f + acc)
      (foldBlocksS 6 (fun n k acc => ctotal (h (listNth ws (blockIdx n k))) f + acc) 0)))))) := by
  dsimp only
  unfold foldBlocksS blockIdx listNth
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ctotal_append, ctotal_nil, Nat.add_zero]
  ac_rfl

theorem gridCatalog_ctotal_28 (w : Kind) (f : GridProfile → Nat) :
    ctotal (gridCatalog w) f =
      foldBlocksS 0 (fun n k acc => ctotal (unpackBlock (blockWord w n k)) f + acc)
      (foldBlocksS 1 (fun n k acc => ctotal (unpackBlock (blockWord w n k)) f + acc)
      (foldBlocksS 2 (fun n k acc => ctotal (unpackBlock (blockWord w n k)) f + acc)
      (foldBlocksS 3 (fun n k acc => ctotal (unpackBlock (blockWord w n k)) f + acc)
      (foldBlocksS 4 (fun n k acc => ctotal (unpackBlock (blockWord w n k)) f + acc)
      (foldBlocksS 5 (fun n k acc => ctotal (unpackBlock (blockWord w n k)) f + acc)
      (foldBlocksS 6 (fun n k acc => ctotal (unpackBlock (blockWord w n k)) f + acc) 0)))))) := by
  cases w <;> exact list28_ctotal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ unpackBlock f

theorem comb_pos_of_le {s i : Nat} (hs : s ≤ 6) (hi : i ≤ s) : 1 ≤ combinations s i := by
  interval_cases s <;> interval_cases i <;> decide +kernel

theorem basis_pos (w : Kind) : 1 ≤ (basis w).unit ∧ 1 ≤ (basis w).size := by
  cases w <;> decide +kernel

theorem k0_k1_fast_eq (w : Kind) {i_row n k : Nat} (hnk : n + k ≤ 6) (hi : i_row ≤ n + k)
    (g : GridProfile) (hgn : g.n = n) (hgk : g.k = k) (hgi : g.i = i_row) (hbase : g.base < 2 ^ 80) :
    let s := Nat.add n k
    let r := Nat.sub s i_row
    let b := basis w
    let d := Bool.rec 4080 4096 b.late
    let den := Nat.mul (pow1020 n) (Nat.mul (Nat.mul (factTab r) (Nat.mul (combTab s i_row)
                 (Nat.mul b.unit (Nat.mul (Nat.pow b.size s) (Nat.pow d k))))) (pow100 r))
    let numScale := Nat.mul S240 (Nat.mul (pow1020 i_row) (combTab s n))
    let p := fixed (basis w) g.toProfile
    Nat.div (Nat.add (Nat.mul numScale g.base) (Nat.sub den 1)) den = k0 p i_row n r ∧
    Nat.div (Nat.add (Nat.mul numScale (Nat.sub (Nat.mul 2 g.extra) g.base)) (Nat.sub den 1)) den = k1 p i_row n r ∧
    Nat.div (Nat.add (Nat.mul numScale g.base) (Nat.sub den 1)) den < 2 ^ 385 := by
  dsimp only
  have hs6 : n + k ≤ 6 := hnk
  have hr6 : n + k - i_row ≤ 6 := by omega
  have hden_eq : Nat.mul (pow1020 n) (Nat.mul (Nat.mul (factTab (Nat.sub (Nat.add n k) i_row))
      (Nat.mul (combTab (Nat.add n k) i_row)
        (Nat.mul (basis w).unit (Nat.mul (Nat.pow (basis w).size (Nat.add n k))
          (Nat.pow (Bool.rec 4080 4096 (basis w).late) k))))) (pow100 (Nat.sub (Nat.add n k) i_row))) =
      ShrincsGolfCandidate.M_69c5c9e117fe512c.AggregateFlow.floorDen (fixed (basis w) g.toProfile)
        (Nat.sub (Nat.add n k) i_row) n := by
    unfold ShrincsGolfCandidate.M_69c5c9e117fe512c.AggregateFlow.floorDen fixed GridProfile.toProfile
    dsimp only
    simp only [nat_add_eq, nat_sub_eq]
    rw [hgn, hgk, hgi, pow1020_eq (by omega), factTab_eq hr6, combTab_eq hs6 hi, pow100_eq, bool_rec_eq]
    simp only [nat_mul_eq]; ac_rfl
  have hden_pos : 1 ≤ ShrincsGolfCandidate.M_69c5c9e117fe512c.AggregateFlow.floorDen
      (fixed (basis w) g.toProfile) (Nat.sub (Nat.add n k) i_row) n := by
    unfold ShrincsGolfCandidate.M_69c5c9e117fe512c.AggregateFlow.floorDen fixed GridProfile.toProfile
    dsimp only; rw [hgn, hgk, hgi]
    have hp1 : 0 < ShrincsGolfCandidate.M_45ad1de739daae36.AggregateOverflow.scale n := Nat.pow_pos (by decide)
    have hp2 : 0 < natFact (n + k - i_row) := by have := hr6; interval_cases (n + k - i_row) <;> decide +kernel
    have hp3 : 0 < combinations (n + k) i_row := comb_pos_of_le hs6 hi
    have ⟨hu, hsz⟩ := basis_pos w
    have hp4 : 0 < (if (basis w).late = true then 4096 else 4080) ^ k :=
      Nat.pow_pos (by cases (basis w).late <;> decide)
    have hp5 : 0 < 100 ^ (n + k - i_row) := Nat.pow_pos (by decide)
    exact Nat.mul_pos hp1 (Nat.mul_pos (Nat.mul_pos hp2 (Nat.mul_pos hp3 (Nat.mul_pos (Nat.mul_pos hu (Nat.pow_pos hsz)) hp4))) hp5)
  have hnum_eq : Nat.mul (Nat.mul S240 (Nat.mul (pow1020 i_row) (combTab (Nat.add n k) n))) g.base =
      ShrincsGolfCandidate.M_45ad1de739daae36.AggregateOverflow.scale i_row * (fixed (basis w) g.toProfile).base * S240 := by
    unfold fixed GridProfile.toProfile; dsimp only
    simp only [nat_add_eq]
    rw [hgn, hgk, pow1020_eq (by omega), combTab_eq hs6 (by omega)]
    simp only [nat_mul_eq]; ac_rfl
  have hnum2_eq : Nat.mul (Nat.mul S240 (Nat.mul (pow1020 i_row) (combTab (Nat.add n k) n)))
      (Nat.sub (Nat.mul 2 g.extra) g.base) =
      ShrincsGolfCandidate.M_45ad1de739daae36.AggregateOverflow.scale i_row *
        (2 * (fixed (basis w) g.toProfile).extra - (fixed (basis w) g.toProfile).base) * S240 := by
    unfold fixed GridProfile.toProfile; dsimp only
    simp only [nat_add_eq]
    rw [hgn, hgk, pow1020_eq (by omega), combTab_eq hs6 (by omega)]
    have hsub : 2 * (combinations (n + k) n * g.extra) - combinations (n + k) n * g.base =
        combinations (n + k) n * (2 * g.extra - g.base) := by
      rw [Nat.mul_left_comm, ← Nat.mul_sub]
    rw [hsub]; simp only [nat_mul_eq, nat_sub_eq]; ac_rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold k0 A156.RowsClosed.Calendar8.up A156.RowsClosed.Window.divCeil
    rw [hden_eq, hnum_eq]
    change (_ + (_ - 1)) / _ = (_ + _ - 1) / _
    congr 1; omega
  · unfold k1 A156.RowsClosed.Calendar8.up A156.RowsClosed.Window.divCeil
    rw [hden_eq, hnum2_eq]
    change (_ + (_ - 1)) / _ = (_ + _ - 1) / _
    congr 1; omega
  · rw [hden_eq]
    refine Nat.lt_of_le_of_lt (ceil_div_le _ _ hden_pos) ?_
    have hpow1020 : pow1020 i_row ≤ 2 ^ 60 := by
      have hi6 : i_row ≤ 6 := by omega
      interval_cases i_row <;> decide +kernel
    have hcomb20 : combTab (Nat.add n k) n ≤ 2 ^ 5 := by
      have hn6 : n ≤ 6 := by omega
      have hk6 : k ≤ 6 := by omega
      interval_cases n <;> interval_cases k <;> first | omega | decide +kernel
    have hS240 : S240 = 2 ^ 240 := rfl
    change S240 * (pow1020 i_row * combTab (n + k) n) * g.base < 2 ^ 385
    rw [hS240]
    have hsc : pow1020 i_row * combTab (n + k) n ≤ 2 ^ 65 := by
      calc pow1020 i_row * combTab (n + k) n ≤ 2 ^ 60 * 2 ^ 5 := Nat.mul_le_mul hpow1020 hcomb20
        _ = 2 ^ 65 := by rw [← Nat.pow_add]
    calc 2 ^ 240 * (pow1020 i_row * combTab (n + k) n) * g.base
        ≤ 2 ^ 240 * 2 ^ 65 * g.base := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsc)
      _ = 2 ^ 305 * g.base := by rw [← Nat.pow_add]
      _ < 2 ^ 305 * 2 ^ 80 := Nat.mul_lt_mul_of_pos_left hbase (Nat.two_pow_pos 305)
      _ = 2 ^ 385 := by rw [← Nat.pow_add]

def bentrySum (f : Nat → Nat → Nat → Nat → Nat) : BEntry → Nat
  | .nil => 0
  | .cons p len a c r => f p len a c + bentrySum f r

def bentryAll (P : Nat → Nat → Nat → Nat → Prop) : BEntry → Prop
  | .nil => True
  | .cons p len a c r => P p len a c ∧ bentryAll P r

def bentryLen : BEntry → Nat
  | .nil => 0
  | .cons _ _ _ _ r => bentryLen r + 1

theorem bentrySum_le_mul {f : Nat → Nat → Nat → Nat → Nat} {B : Nat} {es : BEntry}
    (h : bentryAll (fun p len a c => f p len a c ≤ B) es) :
    bentrySum f es ≤ bentryLen es * B := by
  induction es with
  | nil => simp [bentrySum, bentryLen]
  | cons p len a c r ih =>
    obtain ⟨h1, h2⟩ := h
    rw [bentrySum, bentryLen, Nat.succ_mul, Nat.add_comm (bentryLen r * B) B]
    exact Nat.add_le_add h1 (ih h2)

def isRowMatch (d_row : Bool) (i_row : Nat) (g : GridProfile) : Bool :=
  (d_row == g.debt) && Nat.beq i_row g.i

def aOfProf (w : Kind) (g : GridProfile) : Nat :=
  k0 (fixed (basis w) g.toProfile) g.i g.n (Nat.sub (Nat.add g.n g.k) g.i)

def cOfProf (w : Kind) (g : GridProfile) : Nat :=
  k1 (fixed (basis w) g.toProfile) g.i g.n (Nat.sub (Nat.add g.n g.k) g.i)

structure BlockSplitSpec (w : Kind) (d_row : Bool) (i_row : Nat)
    (gs : List GridProfile) (bs : BlockSplit) : Prop where
  ha0F : bs.a0F = ctotal (gs.filter (fun g => isRowMatch d_row i_row g && !g.inc && Nat.beq (hitTab.get g.hitsIdx).length 0)) (aOfProf w)
  hc0F : bs.c0F = ctotal (gs.filter (fun g => isRowMatch d_row i_row g && !g.inc && Nat.beq (hitTab.get g.hitsIdx).length 0)) (cOfProf w)
  ha0T : bs.a0T = ctotal (gs.filter (fun g => isRowMatch d_row i_row g && g.inc && Nat.beq (hitTab.get g.hitsIdx).length 0)) (aOfProf w)
  hc0T : bs.c0T = ctotal (gs.filter (fun g => isRowMatch d_row i_row g && g.inc && Nat.beq (hitTab.get g.hitsIdx).length 0)) (cOfProf w)
  he1F_NH : ∀ f, bentrySum f bs.e1F_NH = ctotal (gs.filter (fun g => isRowMatch d_row i_row g && !g.inc && Nat.beq (hitTab.get g.hitsIdx).length 1 && !Nat.ble 49 g.hitsIdx)) (fun g => f g.hitsIdx 1 (aOfProf w g) (cOfProf w g))
  he1F_H  : ∀ f, bentrySum f bs.e1F_H  = ctotal (gs.filter (fun g => isRowMatch d_row i_row g && !g.inc && Nat.beq (hitTab.get g.hitsIdx).length 1 && Nat.ble 49 g.hitsIdx)) (fun g => f g.hitsIdx 1 (aOfProf w g) (cOfProf w g))
  he1T_NH : ∀ f, bentrySum f bs.e1T_NH = ctotal (gs.filter (fun g => isRowMatch d_row i_row g && g.inc && Nat.beq (hitTab.get g.hitsIdx).length 1 && !Nat.ble 49 g.hitsIdx)) (fun g => f g.hitsIdx 1 (aOfProf w g) (cOfProf w g))
  he1T_H  : ∀ f, bentrySum f bs.e1T_H  = ctotal (gs.filter (fun g => isRowMatch d_row i_row g && g.inc && Nat.beq (hitTab.get g.hitsIdx).length 1 && Nat.ble 49 g.hitsIdx)) (fun g => f g.hitsIdx 1 (aOfProf w g) (cOfProf w g))
  he2F_NH : ∀ f, bentrySum f bs.e2F_NH = ctotal (gs.filter (fun g => isRowMatch d_row i_row g && !g.inc && Nat.ble 2 (hitTab.get g.hitsIdx).length && !Nat.ble 49 g.hitsIdx)) (fun g => f g.hitsIdx (hitTab.get g.hitsIdx).length (aOfProf w g) (cOfProf w g))
  he2F_H  : ∀ f, bentrySum f bs.e2F_H  = ctotal (gs.filter (fun g => isRowMatch d_row i_row g && !g.inc && Nat.ble 2 (hitTab.get g.hitsIdx).length && Nat.ble 49 g.hitsIdx)) (fun g => f g.hitsIdx (hitTab.get g.hitsIdx).length (aOfProf w g) (cOfProf w g))
  he2T_NH : ∀ f, bentrySum f bs.e2T_NH = ctotal (gs.filter (fun g => isRowMatch d_row i_row g && g.inc && Nat.ble 2 (hitTab.get g.hitsIdx).length && !Nat.ble 49 g.hitsIdx)) (fun g => f g.hitsIdx (hitTab.get g.hitsIdx).length (aOfProf w g) (cOfProf w g))
  he2T_H  : ∀ f, bentrySum f bs.e2T_H  = ctotal (gs.filter (fun g => isRowMatch d_row i_row g && g.inc && Nat.ble 2 (hitTab.get g.hitsIdx).length && Nat.ble 49 g.hitsIdx)) (fun g => f g.hitsIdx (hitTab.get g.hitsIdx).length (aOfProf w g) (cOfProf w g))
  hb_a0F : bs.a0F ≤ gs.length * 2 ^ 385
  hb_a0T : bs.a0T ≤ gs.length * 2 ^ 385
  hb_e1F_NH : bentryAll (fun p len a _ => p < 52 ∧ len = 1 ∧ a < 2 ^ 385) bs.e1F_NH ∧ bentryLen bs.e1F_NH ≤ gs.length
  hb_e1F_H  : bentryAll (fun p len a _ => p < 52 ∧ len = 1 ∧ a < 2 ^ 385) bs.e1F_H  ∧ bentryLen bs.e1F_H  ≤ gs.length
  hb_e1T_NH : bentryAll (fun p len a _ => p < 52 ∧ len = 1 ∧ a < 2 ^ 385) bs.e1T_NH ∧ bentryLen bs.e1T_NH ≤ gs.length
  hb_e1T_H  : bentryAll (fun p len a _ => p < 52 ∧ len = 1 ∧ a < 2 ^ 385) bs.e1T_H  ∧ bentryLen bs.e1T_H  ≤ gs.length
  hb_e2F_NH : bentryAll (fun p len a _ => p < 52 ∧ 2 ≤ len ∧ len ≤ 7 ∧ a < 2 ^ 385) bs.e2F_NH ∧ bentryLen bs.e2F_NH ≤ gs.length
  hb_e2F_H  : bentryAll (fun p len a _ => p < 52 ∧ 2 ≤ len ∧ len ≤ 7 ∧ a < 2 ^ 385) bs.e2F_H  ∧ bentryLen bs.e2F_H  ≤ gs.length
  hb_e2T_NH : bentryAll (fun p len a _ => p < 52 ∧ 2 ≤ len ∧ len ≤ 7 ∧ a < 2 ^ 385) bs.e2T_NH ∧ bentryLen bs.e2T_NH ≤ gs.length
  hb_e2T_H  : bentryAll (fun p len a _ => p < 52 ∧ 2 ≤ len ∧ len ≤ 7 ∧ a < 2 ^ 385) bs.e2T_H  ∧ bentryLen bs.e2T_H  ≤ gs.length

theorem emptySplit_spec (w : Kind) (d_row : Bool) (i_row : Nat) :
    BlockSplitSpec w d_row i_row [] emptySplit := by
  exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
         fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
         Nat.zero_le _, Nat.zero_le _, ⟨trivial, Nat.zero_le _⟩, ⟨trivial, Nat.zero_le _⟩,
         ⟨trivial, Nat.zero_le _⟩, ⟨trivial, Nat.zero_le _⟩, ⟨trivial, Nat.zero_le _⟩,
         ⟨trivial, Nat.zero_le _⟩, ⟨trivial, Nat.zero_le _⟩, ⟨trivial, Nat.zero_le _⟩⟩

theorem rowKey_match_eq (d_row : Bool) {i_row : Nat} (hi : i_row < 8) (x : Nat) :
    Nat.beq (Nat.land (Nat.shiftRight x 6) 15) (Nat.add i_row (Bool.rec 0 8 d_row)) =
      isRowMatch d_row i_row (decodeProfile x) := by
  unfold isRowMatch decodeProfile; dsimp only
  rw [show Nat.land (Nat.shiftRight x 6) 15 = (x / 64) % 16 from by rw [shiftRight_eq_div]; exact land_pow_lit (n := 4) rfl,
      show Nat.land (Nat.shiftRight x 6) 7 = (x / 64) % 8 from by rw [shiftRight_eq_div]; exact land_pow_lit (n := 3) rfl,
      show Nat.land (Nat.shiftRight x 9) 1 = (x / 512) % 2 from by rw [shiftRight_eq_div]; exact land_pow_lit (n := 1) rfl]
  have hdiv : x / 512 = (x / 64) / 8 := by rw [Nat.div_div_eq_div_mul]
  have hsplit : (x / 64) % 16 = (x / 64) % 8 + 8 * ((x / 512) % 2) := by rw [hdiv]; omega
  have hbf : ∀ k, (false == Nat.beq k 1) = true ↔ k ≠ 1 := fun k => by
    rw [show (false == Nat.beq k 1) = !Nat.beq k 1 from by cases Nat.beq k 1 <;> rfl,
        Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Nat.beq_eq]
  have hbt : ∀ k, (true == Nat.beq k 1) = true ↔ k = 1 := fun k => by
    rw [show (true == Nat.beq k 1) = Nat.beq k 1 from by cases Nat.beq k 1 <;> rfl, Nat.beq_eq]
  cases d_row
  · apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Nat.beq_eq, hbf, bool_rec_eq, nat_add_eq]
    omega
  · apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Nat.beq_eq, hbt, bool_rec_eq, nat_add_eq]
    omega

theorem pushSplitIfMatch_spec (w : Kind) (d_row : Bool) {i_row n k : Nat}
    (hnk : n + k ≤ 6) (hi : i_row ≤ n + k) (x : Nat)
    {gs : List GridProfile} {bs : BlockSplit}
    (hbs : BlockSplitSpec w d_row i_row gs bs)
    (hgn : (decodeProfile x).n = n) (hgk : (decodeProfile x).k = k)
    (hp52 : (decodeProfile x).hitsIdx < 52) (hlen7 : (hitTab.get (decodeProfile x).hitsIdx).length ≤ 7)
    (hbase : (decodeProfile x).base < 2 ^ 80) :
    let s := Nat.add n k
    let r := Nat.sub s i_row
    let b := basis w
    let d := Bool.rec 4080 4096 b.late
    let den := Nat.mul (pow1020 n) (Nat.mul (Nat.mul (factTab r) (Nat.mul (combTab s i_row)
                 (Nat.mul b.unit (Nat.mul (Nat.pow b.size s) (Nat.pow d k))))) (pow100 r))
    let numScale := Nat.mul S240 (Nat.mul (pow1020 i_row) (combTab s n))
    let rowKey := Nat.add i_row (Bool.rec 0 8 d_row)
    BlockSplitSpec w d_row i_row (decodeProfile x :: gs)
      (pushSplitIfMatch rowKey numScale den (Nat.sub den 1) x bs) := by
  dsimp only
  set g := decodeProfile x
  have hi8 : i_row < 8 := by omega
  have hrm := rowKey_match_eq d_row hi8 x
  unfold pushSplitIfMatch; rw [hrm, bool_rec_eq]
  have hle_inc : ∀ a b, a ≤ b → a ≤ (b + 1) := fun _ _ h => by omega
  have hle_mul : ∀ a n B, a ≤ n * B → a ≤ (n + 1) * B := fun a n B h => by
    rw [Nat.succ_mul]; omega
  by_cases hm : isRowMatch d_row i_row g = true
  · rw [if_pos hm]
    simp only [bindN_eq]
    have hgi : g.i = i_row := by
      unfold isRowMatch at hm; exact (Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp hm).2).symm
    have hp_eq : Nat.land (Nat.shiftRight x 13) 63 = g.hitsIdx := rfl
    have hm80 : mask80 = m80Mask := by decide +kernel
    have hbase_eq : Nat.land (Nat.shiftRight x 19) mask80 = g.base := by rw [hm80]; rfl
    have hextra_eq : Nat.land (Nat.shiftRight x 99) mask80 = g.extra := by rw [hm80]; rfl
    have hisT_eq : Nat.beq (Nat.land (Nat.shiftRight x 10) 1) 1 = g.inc := rfl
    rw [hp_eq, hitLenPacked_eq hp52, hbase_eq, hextra_eq, hisT_eq]
    obtain ⟨ha_eq, hc_eq, ha_lt⟩ := k0_k1_fast_eq w hnk hi g hgn hgk hgi hbase
    have ha_prof : aOfProf w g = k0 (fixed (basis w) g.toProfile) i_row n (Nat.sub (Nat.add n k) i_row) := by
      unfold aOfProf; rw [hgn, hgk, hgi]
    have hc_prof : cOfProf w g = k1 (fixed (basis w) g.toProfile) i_row n (Nat.sub (Nat.add n k) i_row) := by
      unfold cOfProf; rw [hgn, hgk, hgi]
    rw [ha_eq, hc_eq, ← ha_prof, ← hc_prof]
    rw [ha_eq, ← ha_prof] at ha_lt
    set len := (hitTab.get g.hitsIdx).length
    rw [bool_rec_eq]
    by_cases hl0 : Nat.beq len 0 = true
    · rw [if_pos hl0, bool_rec_eq]
      have hl1 : Nat.beq len 1 = false := by have := Nat.eq_of_beq_eq_true hl0; rw [this]; rfl
      have hl2 : Nat.ble 2 len = false := by have := Nat.eq_of_beq_eq_true hl0; rw [this]; rfl
      cases hinc : g.inc with
      | false =>
        rw [if_neg Bool.false_ne_true]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
                ⟨hbs.hb_e1F_NH.1, hle_inc _ _ hbs.hb_e1F_NH.2⟩, ⟨hbs.hb_e1F_H.1, hle_inc _ _ hbs.hb_e1F_H.2⟩,
                ⟨hbs.hb_e1T_NH.1, hle_inc _ _ hbs.hb_e1T_NH.2⟩, ⟨hbs.hb_e1T_H.1, hle_inc _ _ hbs.hb_e1T_H.2⟩,
                ⟨hbs.hb_e2F_NH.1, hle_inc _ _ hbs.hb_e2F_NH.2⟩, ⟨hbs.hb_e2F_H.1, hle_inc _ _ hbs.hb_e2F_H.2⟩,
                ⟨hbs.hb_e2T_NH.1, hle_inc _ _ hbs.hb_e2T_NH.2⟩, ⟨hbs.hb_e2T_H.1, hle_inc _ _ hbs.hb_e2T_H.2⟩⟩
        · dsimp only; rw [List.filter_cons, hm, hinc, hl0]; simp [ctotal_cons, hbs.ha0F, nat_add_eq, Nat.add_comm]
        · dsimp only; rw [List.filter_cons, hm, hinc, hl0]; simp [ctotal_cons, hbs.hc0F, nat_add_eq, Nat.add_comm]
        · dsimp only; rw [List.filter_cons, hm, hinc]; simp [hbs.ha0T]
        · dsimp only; rw [List.filter_cons, hm, hinc]; simp [hbs.hc0T]
        · intro f; dsimp only; rw [List.filter_cons, hm, hinc, hl1]; simp [hbs.he1F_NH f]
        · intro f; dsimp only; rw [List.filter_cons, hm, hinc, hl1]; simp [hbs.he1F_H f]
        · intro f; dsimp only; rw [List.filter_cons, hm, hinc]; simp [hbs.he1T_NH f]
        · intro f; dsimp only; rw [List.filter_cons, hm, hinc]; simp [hbs.he1T_H f]
        · intro f; dsimp only; rw [List.filter_cons, hm, hinc, hl2]; simp [hbs.he2F_NH f]
        · intro f; dsimp only; rw [List.filter_cons, hm, hinc, hl2]; simp [hbs.he2F_H f]
        · intro f; dsimp only; rw [List.filter_cons, hm, hinc]; simp [hbs.he2T_NH f]
        · intro f; dsimp only; rw [List.filter_cons, hm, hinc]; simp [hbs.he2T_H f]
        · dsimp only; rw [List.length_cons, Nat.succ_mul, nat_add_eq]; exact Nat.add_le_add hbs.hb_a0F (Nat.le_of_lt ha_lt)
        · dsimp only; rw [List.length_cons]; exact hle_mul _ _ _ hbs.hb_a0T
      | true =>
        rw [if_pos rfl]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
                ⟨hbs.hb_e1F_NH.1, hle_inc _ _ hbs.hb_e1F_NH.2⟩, ⟨hbs.hb_e1F_H.1, hle_inc _ _ hbs.hb_e1F_H.2⟩,
                ⟨hbs.hb_e1T_NH.1, hle_inc _ _ hbs.hb_e1T_NH.2⟩, ⟨hbs.hb_e1T_H.1, hle_inc _ _ hbs.hb_e1T_H.2⟩,
                ⟨hbs.hb_e2F_NH.1, hle_inc _ _ hbs.hb_e2F_NH.2⟩, ⟨hbs.hb_e2F_H.1, hle_inc _ _ hbs.hb_e2F_H.2⟩,
                ⟨hbs.hb_e2T_NH.1, hle_inc _ _ hbs.hb_e2T_NH.2⟩, ⟨hbs.hb_e2T_H.1, hle_inc _ _ hbs.hb_e2T_H.2⟩⟩
        · dsimp only; rw [List.filter_cons, hm, hinc]; simp [hbs.ha0F]
        · dsimp only; rw [List.filter_cons, hm, hinc]; simp [hbs.hc0F]
        · dsimp only; rw [List.filter_cons, hm, hinc, hl0]; simp [ctotal_cons, hbs.ha0T, nat_add_eq, Nat.add_comm]
        · dsimp only; rw [List.filter_cons, hm, hinc, hl0]; simp [ctotal_cons, hbs.hc0T, nat_add_eq, Nat.add_comm]
        · intro f; dsimp only; rw [List.filter_cons, hm, hinc]; simp [hbs.he1F_NH f]
        · intro f; dsimp only; rw [List.filter_cons, hm, hinc]; simp [hbs.he1F_H f]
        · intro f; dsimp only; rw [List.filter_cons, hm, hinc, hl1]; simp [hbs.he1T_NH f]
        · intro f; dsimp only; rw [List.filter_cons, hm, hinc, hl1]; simp [hbs.he1T_H f]
        · intro f; dsimp only; rw [List.filter_cons, hm, hinc]; simp [hbs.he2F_NH f]
        · intro f; dsimp only; rw [List.filter_cons, hm, hinc]; simp [hbs.he2F_H f]
        · intro f; dsimp only; rw [List.filter_cons, hm, hinc, hl2]; simp [hbs.he2T_NH f]
        · intro f; dsimp only; rw [List.filter_cons, hm, hinc, hl2]; simp [hbs.he2T_H f]
        · dsimp only; rw [List.length_cons]; exact hle_mul _ _ _ hbs.hb_a0F
        · dsimp only; rw [List.length_cons, Nat.succ_mul, nat_add_eq]; exact Nat.add_le_add hbs.hb_a0T (Nat.le_of_lt ha_lt)
    · rw [if_neg hl0, bool_rec_eq]
      have hl0f : Nat.beq len 0 = false := Bool.eq_false_iff.mpr hl0
      by_cases hl1 : Nat.beq len 1 = true
      · rw [if_pos hl1, bool_rec_eq, bool_rec_eq, bool_rec_eq]
        have hl2 : Nat.ble 2 len = false := by have := Nat.eq_of_beq_eq_true hl1; rw [this]; rfl
        cases hinc : g.inc <;> cases hp49 : Nat.ble 49 g.hitsIdx <;>
        · simp only [Bool.false_eq_true, if_true, if_false]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
                  hle_mul _ _ _ hbs.hb_a0F, hle_mul _ _ _ hbs.hb_a0T,
                  ?_, ?_, ?_, ?_,
                  ⟨hbs.hb_e2F_NH.1, hle_inc _ _ hbs.hb_e2F_NH.2⟩, ⟨hbs.hb_e2F_H.1, hle_inc _ _ hbs.hb_e2F_H.2⟩,
                  ⟨hbs.hb_e2T_NH.1, hle_inc _ _ hbs.hb_e2T_NH.2⟩, ⟨hbs.hb_e2T_H.1, hle_inc _ _ hbs.hb_e2T_H.2⟩⟩
          all_goals first
            | (dsimp only; rw [List.filter_cons, hm, hinc, hl0f]; simp [hbs.ha0F, hbs.hc0F, hbs.ha0T, hbs.hc0T])
            | (intro f; dsimp only; rw [List.filter_cons, hm, hinc, hl1, hp49];
               simp [bentrySum, ctotal_cons, hbs.he1F_NH f, hbs.he1F_H f, hbs.he1T_NH f, hbs.he1T_H f])
            | (intro f; dsimp only; rw [List.filter_cons, hm, hinc, hl2, hp49];
               simp [hbs.he2F_NH f, hbs.he2F_H f, hbs.he2T_NH f, hbs.he2T_H f])
            | exact ⟨⟨⟨hp52, rfl, ha_lt⟩, hbs.hb_e1F_NH.1⟩, by rw [bentryLen, List.length_cons]; exact Nat.add_le_add_right hbs.hb_e1F_NH.2 1⟩
            | exact ⟨⟨⟨hp52, rfl, ha_lt⟩, hbs.hb_e1F_H.1⟩,  by rw [bentryLen, List.length_cons]; exact Nat.add_le_add_right hbs.hb_e1F_H.2 1⟩
            | exact ⟨⟨⟨hp52, rfl, ha_lt⟩, hbs.hb_e1T_NH.1⟩, by rw [bentryLen, List.length_cons]; exact Nat.add_le_add_right hbs.hb_e1T_NH.2 1⟩
            | exact ⟨⟨⟨hp52, rfl, ha_lt⟩, hbs.hb_e1T_H.1⟩,  by rw [bentryLen, List.length_cons]; exact Nat.add_le_add_right hbs.hb_e1T_H.2 1⟩
            | exact ⟨hbs.hb_e1F_NH.1, hle_inc _ _ hbs.hb_e1F_NH.2⟩
            | exact ⟨hbs.hb_e1F_H.1,  hle_inc _ _ hbs.hb_e1F_H.2⟩
            | exact ⟨hbs.hb_e1T_NH.1, hle_inc _ _ hbs.hb_e1T_NH.2⟩
            | exact ⟨hbs.hb_e1T_H.1,  hle_inc _ _ hbs.hb_e1T_H.2⟩
      · rw [if_neg hl1, bool_rec_eq, bool_rec_eq, bool_rec_eq]
        have hl1f : Nat.beq len 1 = false := Bool.eq_false_iff.mpr hl1
        have hlen2 : 2 ≤ len := by
          have hne0 : len ≠ 0 := fun h => hl0 (by rw [h]; rfl)
          have hne1 : len ≠ 1 := fun h => hl1 (by rw [h]; rfl)
          omega
        have hl2 : Nat.ble 2 len = true := Nat.ble_eq_true_of_le hlen2
        cases hinc : g.inc <;> cases hp49 : Nat.ble 49 g.hitsIdx <;>
        · simp only [Bool.false_eq_true, if_true, if_false]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
                  hle_mul _ _ _ hbs.hb_a0F, hle_mul _ _ _ hbs.hb_a0T,
                  ⟨hbs.hb_e1F_NH.1, hle_inc _ _ hbs.hb_e1F_NH.2⟩, ⟨hbs.hb_e1F_H.1, hle_inc _ _ hbs.hb_e1F_H.2⟩,
                  ⟨hbs.hb_e1T_NH.1, hle_inc _ _ hbs.hb_e1T_NH.2⟩, ⟨hbs.hb_e1T_H.1, hle_inc _ _ hbs.hb_e1T_H.2⟩,
                  ?_, ?_, ?_, ?_⟩
          all_goals first
            | (dsimp only; rw [List.filter_cons, hm, hinc, hl0f]; simp [hbs.ha0F, hbs.hc0F, hbs.ha0T, hbs.hc0T])
            | (intro f; dsimp only; rw [List.filter_cons, hm, hinc, hl1f, hp49];
               simp [hbs.he1F_NH f, hbs.he1F_H f, hbs.he1T_NH f, hbs.he1T_H f])
            | (intro f; dsimp only; rw [List.filter_cons, hm, hinc, hl2, hp49];
               simp [bentrySum, ctotal_cons, hbs.he2F_NH f, hbs.he2F_H f, hbs.he2T_NH f, hbs.he2T_H f]; try rfl)
            | exact ⟨⟨⟨hp52, hlen2, hlen7, ha_lt⟩, hbs.hb_e2F_NH.1⟩, by rw [bentryLen, List.length_cons]; exact Nat.add_le_add_right hbs.hb_e2F_NH.2 1⟩
            | exact ⟨⟨⟨hp52, hlen2, hlen7, ha_lt⟩, hbs.hb_e2F_H.1⟩,  by rw [bentryLen, List.length_cons]; exact Nat.add_le_add_right hbs.hb_e2F_H.2 1⟩
            | exact ⟨⟨⟨hp52, hlen2, hlen7, ha_lt⟩, hbs.hb_e2T_NH.1⟩, by rw [bentryLen, List.length_cons]; exact Nat.add_le_add_right hbs.hb_e2T_NH.2 1⟩
            | exact ⟨⟨⟨hp52, hlen2, hlen7, ha_lt⟩, hbs.hb_e2T_H.1⟩,  by rw [bentryLen, List.length_cons]; exact Nat.add_le_add_right hbs.hb_e2T_H.2 1⟩
            | exact ⟨hbs.hb_e2F_NH.1, hle_inc _ _ hbs.hb_e2F_NH.2⟩
            | exact ⟨hbs.hb_e2F_H.1,  hle_inc _ _ hbs.hb_e2F_H.2⟩
            | exact ⟨hbs.hb_e2T_NH.1, hle_inc _ _ hbs.hb_e2T_NH.2⟩
            | exact ⟨hbs.hb_e2T_H.1,  hle_inc _ _ hbs.hb_e2T_H.2⟩
  · rw [if_neg hm]
    have hmf : isRowMatch d_row i_row g = false := Bool.eq_false_iff.mpr hm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            hle_mul _ _ _ hbs.hb_a0F, hle_mul _ _ _ hbs.hb_a0T,
            ⟨hbs.hb_e1F_NH.1, hle_inc _ _ hbs.hb_e1F_NH.2⟩, ⟨hbs.hb_e1F_H.1, hle_inc _ _ hbs.hb_e1F_H.2⟩,
            ⟨hbs.hb_e1T_NH.1, hle_inc _ _ hbs.hb_e1T_NH.2⟩, ⟨hbs.hb_e1T_H.1, hle_inc _ _ hbs.hb_e1T_H.2⟩,
            ⟨hbs.hb_e2F_NH.1, hle_inc _ _ hbs.hb_e2F_NH.2⟩, ⟨hbs.hb_e2F_H.1, hle_inc _ _ hbs.hb_e2F_H.2⟩,
            ⟨hbs.hb_e2T_NH.1, hle_inc _ _ hbs.hb_e2T_NH.2⟩, ⟨hbs.hb_e2T_H.1, hle_inc _ _ hbs.hb_e2T_H.2⟩⟩
    all_goals first
      | (simp only [List.filter_cons, hmf, Bool.false_and, if_false]; exact hbs.ha0F)
      | (simp only [List.filter_cons, hmf, Bool.false_and, if_false]; exact hbs.hc0F)
      | (simp only [List.filter_cons, hmf, Bool.false_and, if_false]; exact hbs.ha0T)
      | (simp only [List.filter_cons, hmf, Bool.false_and, if_false]; exact hbs.hc0T)
      | (intro f; simp only [List.filter_cons, hmf, Bool.false_and, if_false];
         first | exact hbs.he1F_NH f | exact hbs.he1F_H f | exact hbs.he1T_NH f | exact hbs.he1T_H f
               | exact hbs.he2F_NH f | exact hbs.he2F_H f | exact hbs.he2T_NH f | exact hbs.he2T_H f)

theorem blockSplitSpec_perm_append (w : Kind) (d_row : Bool) (i_row : Nat)
    {gs1 gs2 : List GridProfile} {bs : BlockSplit}
    (h : BlockSplitSpec w d_row i_row (gs1 ++ gs2) bs) :
    BlockSplitSpec w d_row i_row (gs2 ++ gs1) bs := by
  have hlen : (gs2 ++ gs1).length = (gs1 ++ gs2).length := by simp [Nat.add_comm]
  have hct : ∀ (p : GridProfile → Bool) (f : GridProfile → Nat),
      ctotal ((gs2 ++ gs1).filter p) f = ctotal ((gs1 ++ gs2).filter p) f := fun p f => by
    simp only [List.filter_append, ctotal_append]; rw [Nat.add_comm]
  exact ⟨h.ha0F.trans (hct _ _).symm, h.hc0F.trans (hct _ _).symm,
         h.ha0T.trans (hct _ _).symm, h.hc0T.trans (hct _ _).symm,
         fun f => (h.he1F_NH f).trans (hct _ _).symm, fun f => (h.he1F_H f).trans (hct _ _).symm,
         fun f => (h.he1T_NH f).trans (hct _ _).symm, fun f => (h.he1T_H f).trans (hct _ _).symm,
         fun f => (h.he2F_NH f).trans (hct _ _).symm, fun f => (h.he2F_H f).trans (hct _ _).symm,
         fun f => (h.he2T_NH f).trans (hct _ _).symm, fun f => (h.he2T_H f).trans (hct _ _).symm,
         hlen ▸ h.hb_a0F, hlen ▸ h.hb_a0T,
         ⟨h.hb_e1F_NH.1, hlen ▸ h.hb_e1F_NH.2⟩, ⟨h.hb_e1F_H.1, hlen ▸ h.hb_e1F_H.2⟩,
         ⟨h.hb_e1T_NH.1, hlen ▸ h.hb_e1T_NH.2⟩, ⟨h.hb_e1T_H.1, hlen ▸ h.hb_e1T_H.2⟩,
         ⟨h.hb_e2F_NH.1, hlen ▸ h.hb_e2F_NH.2⟩, ⟨h.hb_e2F_H.1, hlen ▸ h.hb_e2F_H.2⟩,
         ⟨h.hb_e2T_NH.1, hlen ▸ h.hb_e2T_NH.2⟩, ⟨h.hb_e2T_H.1, hlen ▸ h.hb_e2T_H.2⟩⟩

theorem blockSplitSpec_perm_mid (w : Kind) (d_row : Bool) (i_row : Nat)
    {xs gs : List GridProfile} {g : GridProfile} {bs : BlockSplit}
    (h : BlockSplitSpec w d_row i_row (xs ++ g :: gs) bs) :
    BlockSplitSpec w d_row i_row (g :: (xs ++ gs)) bs := by
  have hlen : (g :: (xs ++ gs)).length = (xs ++ g :: gs).length := by simp; omega
  have hct : ∀ (p : GridProfile → Bool) (f : GridProfile → Nat),
      ctotal ((g :: (xs ++ gs)).filter p) f = ctotal ((xs ++ g :: gs).filter p) f := fun p f => by
    simp only [ctotal_filter, ctotal_append, ctotal_cons]; ac_rfl
  exact ⟨h.ha0F.trans (hct _ _).symm, h.hc0F.trans (hct _ _).symm,
         h.ha0T.trans (hct _ _).symm, h.hc0T.trans (hct _ _).symm,
         fun f => (h.he1F_NH f).trans (hct _ _).symm, fun f => (h.he1F_H f).trans (hct _ _).symm,
         fun f => (h.he1T_NH f).trans (hct _ _).symm, fun f => (h.he1T_H f).trans (hct _ _).symm,
         fun f => (h.he2F_NH f).trans (hct _ _).symm, fun f => (h.he2F_H f).trans (hct _ _).symm,
         fun f => (h.he2T_NH f).trans (hct _ _).symm, fun f => (h.he2T_H f).trans (hct _ _).symm,
         hlen ▸ h.hb_a0F, hlen ▸ h.hb_a0T,
         ⟨h.hb_e1F_NH.1, hlen ▸ h.hb_e1F_NH.2⟩, ⟨h.hb_e1F_H.1, hlen ▸ h.hb_e1F_H.2⟩,
         ⟨h.hb_e1T_NH.1, hlen ▸ h.hb_e1T_NH.2⟩, ⟨h.hb_e1T_H.1, hlen ▸ h.hb_e1T_H.2⟩,
         ⟨h.hb_e2F_NH.1, hlen ▸ h.hb_e2F_NH.2⟩, ⟨h.hb_e2F_H.1, hlen ▸ h.hb_e2F_H.2⟩,
         ⟨h.hb_e2T_NH.1, hlen ▸ h.hb_e2T_NH.2⟩, ⟨h.hb_e2T_H.1, hlen ▸ h.hb_e2T_H.2⟩⟩

theorem blockSplit_spec (w : Kind) (d_row : Bool) {i_row n k : Nat}
    (hnk : n + k ≤ 6) (hi : i_row ≤ n + k) :
    BlockSplitSpec w d_row i_row (unpackBlock (blockWord w n k)) (blockSplit w d_row i_row n k) := by
  obtain ⟨_, hprofs⟩ := blockWord_specs w hnk
  rw [blockSplit_eq w d_row hnk hi]
  unfold refBlockSplit
  have hble : Nat.ble i_row (Nat.add n k) = true := Nat.ble_eq_true_of_le hi
  rw [bool_rec_eq, if_pos hble, bindN_eq, bool_rec_eq]
  set wd := blockWord w n k
  set len := Nat.land wd 65535
  set pk0 := Nat.shiftRight wd 16
  by_cases hl0 : Nat.beq len 0 = true
  · rw [if_pos hl0]
    have h0 : Nat.land wd 65535 = 0 := Nat.eq_of_beq_eq_true hl0
    have hemp : unpackBlock wd = [] := by unfold unpackBlock unpackCatalog; rw [bindN_eq, h0]; rfl
    rw [hemp]; exact emptySplit_spec w d_row i_row
  · rw [if_neg hl0]
    simp only [bindN_eq]
    set s : Nat := Nat.add n k
    set r : Nat := Nat.sub s i_row
    set b := basis w
    set d : Nat := Bool.rec 4080 4096 b.late
    set den : Nat := Nat.mul (pow1020 n) (Nat.mul (Nat.mul (factTab r) (Nat.mul (combTab s i_row)
                 (Nat.mul b.unit (Nat.mul (Nat.pow b.size s) (Nat.pow d k))))) (pow100 r))
    set numScale : Nat := Nat.mul S240 (Nat.mul (pow1020 i_row) (combTab s n))
    set rowKey : Nat := Nat.add i_row (Bool.rec 0 8 d_row)
    have hdivmod : Nat.shiftRight len 3 * 8 + Nat.land len 7 = len := by
      rw [shiftRight_eq_div, show Nat.land len 7 = len % 8 from land_pow_lit (n := 3) rfl]; omega
    have hloop : ∀ q rem pk gs bs,
        BlockSplitSpec w d_row i_row gs bs →
        (∀ g ∈ unpackCatalogAux (Nat.sub (Nat.shiftLeft 1 192) 1) (q * 8 + rem) pk,
          g.n = n ∧ g.k = k ∧ g.hitsIdx < 52 ∧ (hitTab.get g.hitsIdx).length ≤ 7 ∧ g.base < 2 ^ 80) →
        BlockSplitSpec w d_row i_row (unpackCatalogAux (Nat.sub (Nat.shiftLeft 1 192) 1) (q * 8 + rem) pk ++ gs)
          (Nat.rec (motive := fun _ => Nat → BlockSplit → BlockSplit)
            (fun p b => Nat.rec (motive := fun _ => Nat → BlockSplit → BlockSplit) (fun _ b' => b')
              (fun _ ih pk' b' => bindN (Nat.shiftRight pk' 192) fun pk2 => ih pk2 (pushSplitIfMatch rowKey numScale den (Nat.sub den 1) pk' b'))
              rem p b)
            (fun _ ih p b => bindN (Nat.land p mask1536) fun ch =>
              bindN (Nat.shiftRight p 1536) fun p2 => ih p2 (scan8Chunk rowKey numScale den (Nat.sub den 1) ch b))
            q pk bs) := by
      intro q
      induction q with
      | zero =>
        intro rem; rw [Nat.zero_mul, Nat.zero_add]
        induction rem with
        | zero => intro pk gs bs hbs _; simpa [unpackCatalogAux] using hbs
        | succ rem ihrem =>
          intro pk gs bs hbs hall
          change BlockSplitSpec w d_row i_row (unpackCatalogAux _ (rem + 1) pk ++ gs)
            (bindN (Nat.shiftRight pk 192) fun pk2 =>
              Nat.rec (motive := fun _ => Nat → BlockSplit → BlockSplit) (fun _ b' => b')
                (fun _ ih pk' b' => bindN (Nat.shiftRight pk' 192) fun pk2 => ih pk2 (pushSplitIfMatch rowKey numScale den (Nat.sub den 1) pk' b'))
                rem pk2 (pushSplitIfMatch rowKey numScale den (Nat.sub den 1) pk bs))
          rw [bindN_eq]
          unfold unpackCatalogAux at hall ⊢; rw [bindN_eq] at hall ⊢
          have h0 := hall _ List.mem_cons_self
          rw [decodeProfile_land_mod (M := 192) (by decide)] at h0 ⊢
          have hbs1 := pushSplitIfMatch_spec w d_row hnk hi pk hbs h0.1 h0.2.1 h0.2.2.1 h0.2.2.2.1 h0.2.2.2.2
          have hrec := ihrem (Nat.shiftRight pk 192) (decodeProfile pk :: gs) _ hbs1 (fun g hg => hall g (List.mem_cons_of_mem _ hg))
          exact blockSplitSpec_perm_mid w d_row i_row hrec
      | succ q ihq =>
        intro rem pk gs bs hbs hall
        change BlockSplitSpec w d_row i_row (unpackCatalogAux _ ((q + 1) * 8 + rem) pk ++ gs)
          (bindN (Nat.land pk mask1536) fun ch => bindN (Nat.shiftRight pk 1536) fun p2 =>
            Nat.rec (motive := fun _ => Nat → BlockSplit → BlockSplit)
              (fun p b => Nat.rec (motive := fun _ => Nat → BlockSplit → BlockSplit) (fun _ b' => b')
                (fun _ ih pk' b' => bindN (Nat.shiftRight pk' 192) fun pk2 => ih pk2 (pushSplitIfMatch rowKey numScale den (Nat.sub den 1) pk' b'))
                rem p b)
              (fun _ ih p b => bindN (Nat.land p mask1536) fun ch =>
                bindN (Nat.shiftRight p 1536) fun p2 => ih p2 (scan8Chunk rowKey numScale den (Nat.sub den 1) ch b))
              q p2 (scan8Chunk rowKey numScale den (Nat.sub den 1) ch bs))
        rw [bindN_eq, bindN_eq]
        rw [show (q + 1) * 8 + rem = (q * 8 + rem) + 8 by omega, unpackCatalogAux_add8] at hall ⊢
        simp only [decodeProfile_land_mod (M := 192) (by decide)] at hall ⊢
        have hsr0 : Nat.shiftRight pk 0 = pk := by rw [shiftRight_eq_div, Nat.pow_zero, Nat.div_one]
        have hstep : ∀ j (hj : j < 8) gs' bs', BlockSplitSpec w d_row i_row gs' bs' →
            BlockSplitSpec w d_row i_row (decodeProfile (Nat.shiftRight pk (192 * j)) :: gs')
              (pushSplitIfMatch rowKey numScale den (Nat.sub den 1) (Nat.shiftRight (Nat.land pk mask1536) (192 * j)) bs') := by
          intro j hj gs' bs' hbs'
          have hmem : decodeProfile (Nat.shiftRight pk (192 * j)) ∈
              decodeProfile pk :: decodeProfile (pk.shiftRight 192) :: decodeProfile (pk.shiftRight 384) ::
              decodeProfile (pk.shiftRight 576) :: decodeProfile (pk.shiftRight 768) :: decodeProfile (pk.shiftRight 960) ::
              decodeProfile (pk.shiftRight 1152) :: decodeProfile (pk.shiftRight 1344) ::
              unpackCatalogAux (Nat.sub (Nat.shiftLeft 1 192) 1) (q * 8 + rem) (pk.shiftRight 1536) := by
            interval_cases j <;> simp only [Nat.mul_zero, Nat.mul_one,
              show 192 * 2 = 384 from rfl, show 192 * 3 = 576 from rfl, show 192 * 4 = 768 from rfl,
              show 192 * 5 = 960 from rfl, show 192 * 6 = 1152 from rfl, show 192 * 7 = 1344 from rfl,
              hsr0, List.mem_cons, true_or, or_true]
          have hg := hall _ hmem
          have hps := pushSplitIfMatch_spec w d_row hnk hi (Nat.shiftRight pk (192 * j)) hbs'
            hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2
          dsimp only at hps
          rwa [← pushSplitIfMatch_shift_land1536 hj bs'] at hps
        have hsr0' : Nat.shiftRight (Nat.land pk mask1536) 0 = Nat.land pk mask1536 := by
          rw [shiftRight_eq_div, Nat.pow_zero, Nat.div_one]
        have h1 : 192 * 1 = 192 := rfl; have h2 : 192 * 2 = 384 := rfl; have h3 : 192 * 3 = 576 := rfl
        have h4 : 192 * 4 = 768 := rfl; have h5 : 192 * 5 = 960 := rfl; have h6 : 192 * 6 = 1152 := rfl
        have h7 : 192 * 7 = 1344 := rfl
        have hs0 := hstep 0 (by decide) gs bs hbs
        rw [Nat.mul_zero, hsr0, hsr0'] at hs0
        have hs1 := hstep 1 (by decide) _ _ hs0; rw [h1] at hs1
        have hs2 := hstep 2 (by decide) _ _ hs1; rw [h2] at hs2
        have hs3 := hstep 3 (by decide) _ _ hs2; rw [h3] at hs3
        have hs4 := hstep 4 (by decide) _ _ hs3; rw [h4] at hs4
        have hs5 := hstep 5 (by decide) _ _ hs4; rw [h5] at hs5
        have hs6 := hstep 6 (by decide) _ _ hs5; rw [h6] at hs6
        have hs7 := hstep 7 (by decide) _ _ hs6; rw [h7] at hs7
        have hrec := ihq rem (Nat.shiftRight pk 1536) _ _ hs7 (fun g hg =>
          hall g (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg)))))))))
        have hreord : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 : GridProfile) (xs ys : List GridProfile) (b : BlockSplit),
            BlockSplitSpec w d_row i_row (xs ++ a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: a0 :: ys) b →
            BlockSplitSpec w d_row i_row (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: (xs ++ ys)) b := by
          intro a0 a1 a2 a3 a4 a5 a6 a7 xs ys b hb
          have hct := fun p f => ctotal_filter_perm8 p f a0 a1 a2 a3 a4 a5 a6 a7 xs ys
          have hln : (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: (xs ++ ys)).length =
                     (xs ++ a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: a0 :: ys).length := by simp; omega
          exact ⟨hb.ha0F.trans (hct _ _).symm, hb.hc0F.trans (hct _ _).symm,
                 hb.ha0T.trans (hct _ _).symm, hb.hc0T.trans (hct _ _).symm,
                 fun f => (hb.he1F_NH f).trans (hct _ _).symm, fun f => (hb.he1F_H f).trans (hct _ _).symm,
                 fun f => (hb.he1T_NH f).trans (hct _ _).symm, fun f => (hb.he1T_H f).trans (hct _ _).symm,
                 fun f => (hb.he2F_NH f).trans (hct _ _).symm, fun f => (hb.he2F_H f).trans (hct _ _).symm,
                 fun f => (hb.he2T_NH f).trans (hct _ _).symm, fun f => (hb.he2T_H f).trans (hct _ _).symm,
                 hln ▸ hb.hb_a0F, hln ▸ hb.hb_a0T,
                 ⟨hb.hb_e1F_NH.1, hln ▸ hb.hb_e1F_NH.2⟩, ⟨hb.hb_e1F_H.1, hln ▸ hb.hb_e1F_H.2⟩,
                 ⟨hb.hb_e1T_NH.1, hln ▸ hb.hb_e1T_NH.2⟩, ⟨hb.hb_e1T_H.1, hln ▸ hb.hb_e1T_H.2⟩,
                 ⟨hb.hb_e2F_NH.1, hln ▸ hb.hb_e2F_NH.2⟩, ⟨hb.hb_e2F_H.1, hln ▸ hb.hb_e2F_H.2⟩,
                 ⟨hb.hb_e2T_NH.1, hln ▸ hb.hb_e2T_NH.2⟩, ⟨hb.hb_e2T_H.1, hln ▸ hb.hb_e2T_H.2⟩⟩
        exact hreord _ _ _ _ _ _ _ _ _ _ _ hrec
    have hunp : unpackBlock wd = unpackCatalogAux (Nat.sub (Nat.shiftLeft 1 192) 1) (Nat.shiftRight len 3 * 8 + Nat.land len 7) pk0 := by
      unfold unpackBlock unpackCatalog; rw [bindN_eq, hdivmod]
    have hmain := hloop (Nat.shiftRight len 3) (Nat.land len 7) pk0 [] emptySplit (emptySplit_spec w d_row i_row)
      (fun g hg => by have := hprofs g (hunp ▸ hg); exact ⟨this.1, this.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2⟩)
    rw [List.append_nil, ← hunp] at hmain
    unfold scanBlockSplit8; dsimp only; exact hmain

theorem sliceOfLen_eq_part (plan : Plan) (d_row : Bool) (i_row : Nat)
    (g : GridProfile) (hd : g.debt = d_row) (hi : g.i = i_row) (hp : g.hitsIdx < 52) :
    sliceOfLen plan d_row i_row (Nat.add g.n g.k) (hitTab.get g.hitsIdx).length = part plan g := by
  unfold sliceOfLen part level ShrincsGolfCandidate.M_69c5c9e117fe512c.AggregateFlow.partOf
  have hb0 : (g.hitsIdx == 0) = Nat.beq g.hitsIdx 0 := by cases g.hitsIdx <;> rfl
  rw [hd, hi, hb0, ← hitLen_zero_iff hp]
  simp only [bool_rec_eq]
  have hne1 : (if Nat.beq i_row 1 = true then 0 else 1) = (if (i_row != 1) = true then 1 else 0) := by
    by_cases h1 : i_row = 1
    · subst h1; rfl
    · have hf : Nat.beq i_row 1 = false := Bool.eq_false_iff.mpr (fun h => h1 (Nat.eq_of_beq_eq_true h))
      have ht : (i_row != 1) = true := by simp [h1]
      rw [hf, ht]; rfl
  cases d_row <;> cases Nat.beq (hitTab.get g.hitsIdx).length 0 <;>
    simp only [Bool.false_eq_true, Bool.false_and, Bool.true_and, if_false, if_true, hne1, nat_sub_eq, Nat.sub_zero]

-- 8.3 Unified `Oracle` & `OracleMatches` Theorem (`evalK0Half` + `evalGroupHalf`)

structure Oracle where
  S : Nat → Bool → Nat × Nat
  P1NH : Nat → Nat → Nat
  P1H  : Nat → Nat → Nat
  P2NH : Nat → Nat → Nat
  P2H  : Nat → Nat → Nat
  V    : Nat → Nat

structure OracleMatches (q : Stage) (bitsY : Nat) (rY : Tab Nat)
    (i_row : Nat) (d_inc : Bool) (F : Frame) (O : Oracle) : Prop where
  hS : ∀ r c, O.S r c = F.stock i_row r c
  hP0 : F.cost d_inc i_row [] 0 = Q192
  hP1 : ∀ p < 52, (hitTab.get p).length = 1 → ∀ kc < 7,
    (if Nat.ble 49 p then O.P1H p kc else O.P1NH p kc) = F.cost d_inc i_row (hitTab.get p) kc
  hP2 : ∀ p < 52, 2 ≤ (hitTab.get p).length → ∀ kc < 7,
    (if Nat.ble 49 p then O.P2H p kc else O.P2NH p kc) = F.cost d_inc i_row (hitTab.get p) kc
  hP_lt : ∀ p < 52, ∀ kc < 7,
    O.P1NH p kc < 2 ^ 587 ∧ O.P1H p kc < 2 ^ 587 ∧ O.P2NH p kc < 2 ^ 587 ∧ O.P2H p kc < 2 ^ 587
  hReset : ∀ n < 8, ∀ k, 4 ≤ k → k < 16 →
    F.after d_inc n k = Digits.rows bitsY rY d_inc (tagTab.get 0) n
  hV0 : ∀ n < 8, ∀ u < 4, ∀ h,
    O.V (Nat.add (Nat.shiftLeft n 2) u) = encode (transfer q.j h u 0 0 (F.after d_inc n u))
  hV1 : ∀ n < 8, ∀ u < 4, ∀ h,
    O.V (Nat.add 32 (Nat.add (Nat.shiftLeft n 2) u)) = encode (transfer q.j h u 1 0 (F.after d_inc n u))

def evalRPlanOracle (O : Oracle) (rp : RPlan) : Nat :=
  RPlan.rec
    0
    (fun r u0 f1NH f1H f2NH f2H t1NH t1H t2NH t2H _ rec =>
      let uF := Nat.add u0 (Nat.add (evalBChunkSpec O.P1NH f1NH)
        (Nat.add (evalBChunkSpec O.P1H f1H) (Nat.add (evalBChunkSpec O.P2NH f2NH) (evalBChunkSpec O.P2H f2H))))
      let uT := Nat.add (evalBChunkSpec O.P1NH t1NH)
        (Nat.add (evalBChunkSpec O.P1H t1H) (Nat.add (evalBChunkSpec O.P2NH t2NH) (evalBChunkSpec O.P2H t2H)))
      Nat.add (Nat.add (dotStock (O.S r false) uF) (dotStock (O.S r true) uT)) rec)
    rp

theorem evalRPlanK0_step (q : Stage) (z i_row : Nat) (late : Bool) (ugs y7 y3 : Nat) (hd : Bool)
    (r u0 : Nat) (f1NH f1H f2NH f2H t1NH t1H t2NH t2H : BChunk) (rest : RPlan) :
    evalRPlanK0 q z i_row late ugs y7 y3 hd (.step r u0 f1NH f1H f2NH f2H t1NH t1H t2NH t2H rest) =
      bindN (Nat.add (evalStepNH q z y7 y3 u0 f1NH f2NH) (evalStepH q z y7 y3 hd f1H f2H)) fun uF =>
      bindN (Nat.add (evalStepNH q z y7 y3 0  t1NH t2NH) (evalStepH q z y7 y3 hd t1H t2H)) fun uT =>
      Nat.add
        (Nat.add
          (Bool.rec (dotStock (eStockPair q z i_row late ugs r false) uF) 0 (Nat.beq uF 0))
          (Bool.rec (dotStock (eStockPair q z i_row late ugs r true)  uT) 0 (Nat.beq uT 0)))
        (evalRPlanK0 q z i_row late ugs y7 y3 hd rest) := rfl

theorem evalRPlanOracle_step (O : Oracle)
    (r u0 : Nat) (f1NH f1H f2NH f2H t1NH t1H t2NH t2H : BChunk) (rest : RPlan) :
    evalRPlanOracle O (.step r u0 f1NH f1H f2NH f2H t1NH t1H t2NH t2H rest) =
      let uF := Nat.add u0 (Nat.add (evalBChunkSpec O.P1NH f1NH)
        (Nat.add (evalBChunkSpec O.P1H f1H) (Nat.add (evalBChunkSpec O.P2NH f2NH) (evalBChunkSpec O.P2H f2H))))
      let uT := Nat.add (evalBChunkSpec O.P1NH t1NH)
        (Nat.add (evalBChunkSpec O.P1H t1H) (Nat.add (evalBChunkSpec O.P2NH t2NH) (evalBChunkSpec O.P2H t2H)))
      Nat.add (Nat.add (dotStock (O.S r false) uF) (dotStock (O.S r true) uT)) (evalRPlanOracle O rest) := rfl

theorem evalRPlanK0_eq_oracle (q : Stage) (z i_row : Nat) (late : Bool) (ugs y7 y3 : Nat) (hd : Bool) (rp : RPlan) :
    evalRPlanK0 q z i_row late ugs y7 y3 hd rp =
      evalRPlanOracle
        ⟨eStockPair q z i_row late ugs,
         fun p kc => priceAtIdx q z p (Nat.add y7 kc),
         fun p kc => if hd then priceAtIdx q z (Nat.add p 3) (Nat.add y7 kc) else priceAtIdx q z p (Nat.add y7 kc),
         fun p kc => priceAtIdx q z p (Nat.add y3 kc),
         fun p kc => if hd then priceAtIdx q z (Nat.add p 3) (Nat.add y3 kc) else priceAtIdx q z p (Nat.add y3 kc),
         fun _ => 0⟩ rp := by
  induction rp with
  | nil => rfl
  | step r u0 f1NH f1H f2NH f2H t1NH t1H t2NH t2H rest ih =>
    rw [evalRPlanK0_step, evalRPlanOracle_step, bindN_eq, bindN_eq, dotStock_ite, dotStock_ite, ih]
    unfold evalStepNH evalStepH; dsimp only
    rw [evalBChunkNH_eq_spec, evalBChunkNH_eq_spec, evalBChunkNH_eq_spec, evalBChunkNH_eq_spec,
        evalBChunkHead_eq_spec, evalBChunkHead_eq_spec, evalBChunkHead_eq_spec, evalBChunkHead_eq_spec]
    have h1 : ∀ a b c d e : Nat, Nat.add (Nat.add a (Nat.add b c)) (Nat.add d e) = Nat.add a (Nat.add b (Nat.add d (Nat.add c e))) :=
      fun a b c d e => by simp only [nat_add_eq]; ac_rfl
    have h2 : ∀ b c d e : Nat, Nat.add (Nat.add 0 (Nat.add b c)) (Nat.add d e) = Nat.add b (Nat.add d (Nat.add c e)) :=
      fun b c d e => by simp only [nat_add_eq, Nat.zero_add]; ac_rfl
    rw [h1, h2]

theorem evalRPlanGroup_step (q : Stage) (z : Nat) (late d_inc : Bool) (i_row m cls : Nat)
    (r u0 : Nat) (f1NH f1H f2NH f2H t1NH t1H t2NH t2H : BChunk) (rest : RPlan) :
    evalRPlanGroup q z late d_inc i_row m cls (.step r u0 f1NH f1H f2NH f2H t1NH t1H t2NH t2H rest) =
      bindN (Nat.add u0
        (Nat.add (gEvalBChunk q z late d_inc i_row m cls 7 f1NH)
        (Nat.add (gEvalBChunk q z late d_inc i_row m cls 7 f1H)
        (Nat.add (gEvalBChunk q z late d_inc i_row m cls 3 f2NH)
                 (gEvalBChunk q z late d_inc i_row m cls 3 f2H))))) fun uF =>
      bindN (Nat.add (gEvalBChunk q z late d_inc i_row m cls 7 t1NH)
        (Nat.add (gEvalBChunk q z late d_inc i_row m cls 7 t1H)
        (Nat.add (gEvalBChunk q z late d_inc i_row m cls 3 t2NH)
                 (gEvalBChunk q z late d_inc i_row m cls 3 t2H)))) fun uT =>
      Nat.add
        (Nat.add
          (Bool.rec (dotStock (gStockPair q z late i_row m cls r false) uF) 0 (Nat.beq uF 0))
          (Bool.rec (dotStock (gStockPair q z late i_row m cls r true)  uT) 0 (Nat.beq uT 0)))
        (evalRPlanGroup q z late d_inc i_row m cls rest) := rfl

theorem evalRPlanGroup_eq_oracle (q : Stage) (z : Nat) (late d_inc : Bool) (i_row m cls : Nat) (rp : RPlan) :
    evalRPlanGroup q z late d_inc i_row m cls rp =
      evalRPlanOracle
        ⟨gStockPair q z late i_row m cls,
         fun p kc => gPrice q z late d_inc i_row m cls p 7 kc,
         fun p kc => gPrice q z late d_inc i_row m cls p 7 kc,
         fun p kc => gPrice q z late d_inc i_row m cls p 3 kc,
         fun p kc => gPrice q z late d_inc i_row m cls p 3 kc,
         fun _ => 0⟩ rp := by
  induction rp with
  | nil => rfl
  | step r u0 f1NH f1H f2NH f2H t1NH t1H t2NH t2H rest ih =>
    rw [evalRPlanGroup_step, evalRPlanOracle_step, bindN_eq, bindN_eq, dotStock_ite, dotStock_ite, ih]; rfl

-- Per-profile reset/local decomposition
def resetPairF (O : Oracle) (w : Kind) (bitsY : Nat) (rY : Tab Nat) (d_inc : Bool) (g : GridProfile) : Nat × Nat :=
  let len := (hitTab.get g.hitsIdx).length
  let a := aOfProf w g
  let c := cOfProf w g
  let p := g.hitsIdx
  if len = 0 then
    if Nat.ble 4 g.k then
      let v := Nat.mul Q192 (rVecNoneD bitsY rY d_inc g.n g.k)
      (a * v, c * v)
    else (0, 0)
  else if len = 1 then
    let P := if Nat.ble 49 p then O.P1H p else O.P1NH p
    let vP1 := if Nat.ble 4 (g.k + 1) then P 0 * rVecPinD bitsY rY d_inc g.n (g.k + 1) else 0
    let vP2 := if Nat.ble 4 (g.k + 2) then P 1 * rVecPinD bitsY rY d_inc g.n (g.k + 2) else 0
    let vP3 := if Nat.ble 4 (g.k + 3) then P 2 * rVecPinD bitsY rY d_inc g.n (g.k + 3) else 0
    let vB  := P 3 * rVecBothD bitsY rY d_inc g.n
    let vT  := P 4 * rVecTopD  bitsY rY d_inc g.n
    let tot := vP1 + vP2 + vP3 + vB + vT
    (a * tot, c * tot)
  else
    let P := if Nat.ble 49 p then O.P2H p else O.P2NH p
    let v0 := P 0 * rVecPinD bitsY rY d_inc g.n (g.k + 2 * len)
    let v1 := P 1 * rVecPinD bitsY rY d_inc g.n (g.k + 3 * len)
    (a * (v0 + v1), c * (v0 + v1))

def resetPairT (O : Oracle) (w : Kind) (bitsY : Nat) (rY : Tab Nat) (d_inc : Bool) (g : GridProfile) : Nat × Nat :=
  let len := (hitTab.get g.hitsIdx).length
  let a := aOfProf w g
  let c := cOfProf w g
  let p := g.hitsIdx
  if len = 0 then (0, 0)
  else if len = 1 then
    let P := if Nat.ble 49 p then O.P1H p else O.P1NH p
    let vB := P 5 * rVecBothD bitsY rY d_inc g.n
    let vT := P 6 * rVecTopD  bitsY rY d_inc g.n
    (a * (vB + vT), c * (vB + vT))
  else
    let P := if Nat.ble 49 p then O.P2H p else O.P2NH p
    let vC := P 2 * rVecCutD bitsY rY d_inc g.n
    (a * vC, c * vC)

def localValOf (O : Oracle) (w : Kind) (i_row : Nat) (g : GridProfile) : Nat :=
  let len := (hitTab.get g.hitsIdx).length
  let a := aOfProf w g
  let c := cOfProf w g
  let r := Nat.sub (Nat.add g.n g.k) i_row
  let st := O.S r false
  if len = 0 then
    if Nat.ble 4 g.k then 0
    else (st.1 * (Q192 * a) + st.2 * (Q192 * c)) * O.V (Nat.add (Nat.shiftLeft g.n 2) g.k)
  else if len = 1 then
    let p := g.hitsIdx
    let P := if Nat.ble 49 p then O.P1H p else O.P1NH p
    let t1 := if Nat.ble 4 (g.k + 1) then 0 else (st.1 * (P 0 * a) + st.2 * (P 0 * c)) * O.V (Nat.add 32 (Nat.add (Nat.shiftLeft g.n 2) (g.k + 1)))
    let t2 := if Nat.ble 4 (g.k + 2) then 0 else (st.1 * (P 1 * a) + st.2 * (P 1 * c)) * O.V (Nat.add 32 (Nat.add (Nat.shiftLeft g.n 2) (g.k + 2)))
    let t3 := if Nat.ble 4 (g.k + 3) then 0 else (st.1 * (P 2 * a) + st.2 * (P 2 * c)) * O.V (Nat.add 32 (Nat.add (Nat.shiftLeft g.n 2) (g.k + 3)))
    t1 + t2 + t3
  else 0

def localLoOf (O : Oracle) (w : Kind) (g : GridProfile) : Nat :=
  let len := (hitTab.get g.hitsIdx).length
  let a := aOfProf w g
  if len = 0 then
    if Nat.ble 4 g.k then 0 else Q192 * a
  else if len = 1 then
    let p := g.hitsIdx
    let P := if Nat.ble 49 p then O.P1H p else O.P1NH p
    let l1 := if Nat.ble 4 (g.k + 1) then 0 else P 0 * a
    let l2 := if Nat.ble 4 (g.k + 2) then 0 else P 1 * a
    let l3 := if Nat.ble 4 (g.k + 3) then 0 else P 2 * a
    l1 + l2 + l3
  else 0

theorem rVec_eq_frame {q : Stage} {bitsY : Nat} {rY : Tab Nat} {i_row : Nat} {d_inc : Bool}
    {F : Frame} {O : Oracle} (hO : OracleMatches q bitsY rY i_row d_inc F O)
    (hj : q.j ≠ 0) {n k pin h : Nat} (hn : n < 8) :
    (4 ≤ k → k < 16 → rVecNoneD bitsY rY d_inc n k = encode (transfer q.j h k 0 0 (F.after d_inc n k))) ∧
    (4 ≤ k + pin → k + pin < 16 → rVecPinD bitsY rY d_inc n (k + pin) = encode (transfer q.j h k 1 pin (F.after d_inc n (k + pin)))) ∧
    (rVecBothD bitsY rY d_inc n = encode (transfer q.j h k 2 pin (F.after d_inc n 4))) ∧
    (rVecTopD  bitsY rY d_inc n = extra 2 (F.after d_inc n 4)) ∧
    (rVecCutD  bitsY rY d_inc n = encode (transfer q.j h k 3 pin (F.after d_inc n 4))) := by
  have h0 := recAtTag_eq bitsY rY d_inc n (ti := 0) (by decide)
  dsimp only at h0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hk4 hk16
    unfold rVecNoneD; rw [bindN_eq, bindN_eq, nat_add_eq, Nat.zero_add, hO.hReset n hn k hk4 hk16, h0]
    exact recToVecNone_eq bitsY _ q.j h k hj
  · intro hk4 hk16
    unfold rVecPinD; rw [bindN_eq, bindN_eq, nat_add_eq, Nat.zero_add, hO.hReset n hn (k + pin) hk4 hk16, h0]
    exact recToVecPin_eq bitsY _ q.j h k pin hj
  · unfold rVecBothD; rw [bindN_eq, bindN_eq, nat_add_eq, Nat.zero_add, hO.hReset n hn 4 (by decide) (by decide), h0]
    exact recToVecBoth_eq bitsY _ q.j h k pin hj
  · unfold rVecTopD; rw [bindN_eq, bindN_eq, nat_add_eq, Nat.zero_add, hO.hReset n hn 4 (by decide) (by decide), h0]
    exact recToVecTop_eq bitsY _
  · unfold rVecCutD; rw [bindN_eq, bindN_eq, nat_add_eq, Nat.zero_add, hO.hReset n hn 4 (by decide) (by decide), h0]
    exact recToVecCut_eq bitsY _ q.j h k pin hj

theorem transfer_pin_shift (j h k pin : Nat) (v : Vector) :
    transfer j h k 1 pin v = transfer j h (k + pin) 1 0 v := by
  unfold transfer; simp only [nat_add_eq, Nat.add_zero]

theorem walk_len0_reset_alg (a c sF1 sF2 sT1 sT2 Q v : Nat) :
    Nat.mul (sF1 * a + sF2 * c) (Nat.mul Q v) =
      (sF1 * (a * Nat.mul Q v) + sF2 * (c * Nat.mul Q v)) + (sT1 * 0 + sT2 * 0) + 0 := by
  simp only [nat_mul_eq, Nat.mul_zero, Nat.add_zero, Nat.add_mul]; ac_rfl

theorem walk_len0_local_alg (a c sF1 sF2 sT1 sT2 Q v : Nat) :
    Nat.mul (sF1 * a + sF2 * c) (Nat.mul Q v) =
      (sF1 * 0 + sF2 * 0) + (sT1 * 0 + sT2 * 0) + (sF1 * (Q * a) + sF2 * (Q * c)) * v := by
  simp only [nat_mul_eq, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.add_mul]; ac_rfl

theorem walk_len1_alg (a c sF1 sF2 sT1 sT2 p0 p1 p2 p3 p4 p5 p6 v1 v2 v3 vB vT l1 l2 l3 : Nat)
    (b1 b2 b3 : Bool) :
    Nat.add
      (Nat.mul (sF1 * a + sF2 * c)
        (Nat.add (p0 * if b1 = true then v1 else l1)
          (Nat.add (p1 * if b2 = true then v2 else l2)
            (Nat.add (p2 * if b3 = true then v3 else l3)
              (p3 * vB + p4 * vT)))))
      (Nat.mul (sT1 * a + sT2 * c) (p5 * vB + p6 * vT)) =
    (sF1 * (a * ((if b1 = true then p0 * v1 else 0) + (if b2 = true then p1 * v2 else 0) +
                 (if b3 = true then p2 * v3 else 0) + p3 * vB + p4 * vT)) +
     sF2 * (c * ((if b1 = true then p0 * v1 else 0) + (if b2 = true then p1 * v2 else 0) +
                 (if b3 = true then p2 * v3 else 0) + p3 * vB + p4 * vT))) +
    (sT1 * (a * (p5 * vB + p6 * vT)) + sT2 * (c * (p5 * vB + p6 * vT))) +
    ((if b1 = true then 0 else (sF1 * (p0 * a) + sF2 * (p0 * c)) * l1) +
     (if b2 = true then 0 else (sF1 * (p1 * a) + sF2 * (p1 * c)) * l2) +
     (if b3 = true then 0 else (sF1 * (p2 * a) + sF2 * (p2 * c)) * l3)) := by
  have hite : ∀ (b : Bool) (p v l : Nat),
      (sF1 * a + sF2 * c) * (p * if b = true then v else l) =
        (sF1 * (a * if b = true then p * v else 0) + sF2 * (c * if b = true then p * v else 0)) +
        (if b = true then 0 else (sF1 * (p * a) + sF2 * (p * c)) * l) := fun b p v l => by
    cases b <;> simp only [Bool.false_eq_true, if_true, if_false, Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.mul_add, Nat.add_mul] <;> ac_rfl
  simp only [nat_add_eq, nat_mul_eq, Nat.mul_add, hite]
  simp only [Nat.add_mul, Nat.mul_add]; ac_rfl

theorem walk_len2_alg (a c sF1 sF2 sT1 sT2 p0 p1 p2 v0 v1 vC : Nat) :
    Nat.add (Nat.mul (sF1 * a + sF2 * c) (Nat.add (p0 * v0) (p1 * v1)))
      (Nat.mul (sT1 * a + sT2 * c) (p2 * vC)) =
    (sF1 * (a * (p0 * v0 + p1 * v1)) + sF2 * (c * (p0 * v0 + p1 * v1))) +
    (sT1 * (a * (p2 * vC)) + sT2 * (c * (p2 * vC))) + 0 := by
  simp only [nat_add_eq, nat_mul_eq, Nat.add_zero, Nat.mul_add, Nat.add_mul]; ac_rfl

theorem walk_split_profile {q : Stage} {bitsY : Nat} {rY : Tab Nat} {i_row : Nat} {d_inc : Bool}
    {F : Frame} {O : Oracle} (hO : OracleMatches q bitsY rY i_row d_inc F O) (hj : q.j ≠ 0)
    (g : GridProfile) (hgi : g.i = i_row) (hgd : g.inc = d_inc)
    (hnk : g.n + g.k ≤ 6) (hp52 : g.hitsIdx < 52) (hlen7 : (hitTab.get g.hitsIdx).length ≤ 7) :
    let r := Nat.sub (Nat.add g.n g.k) i_row
    let rF := resetPairF O q.w bitsY rY d_inc g
    let rT := resetPairT O q.w bitsY rY d_inc g
    walk F q.j (compile q.w g) =
      ((O.S r false).1 * rF.1 + (O.S r false).2 * rF.2) +
      ((O.S r true).1  * rT.1 + (O.S r true).2  * rT.2) +
      localValOf O q.w i_row g := by
  dsimp only
  rw [compile, prepared]
  unfold walk; dsimp only
  rw [if_pos (Or.inl hj), hgi, hgd]
  set r := Nat.sub (Nat.add g.n g.k) i_row
  set a := aOfProf q.w g
  set c := cOfProf q.w g
  have ha : k0 (fixed (basis q.w) g.toProfile) i_row g.n r = a := by unfold a aOfProf; rw [hgi]
  have hc : k1 (fixed (basis q.w) g.toProfile) i_row g.n r = c := by unfold c cOfProf; rw [hgi]
  rw [ha, hc]
  have hwF : weight (F.stock i_row r false) a c = (O.S r false).1 * a + (O.S r false).2 * c := by
    unfold weight; rw [← hO.hS r false]; rfl
  have hwT : weight (F.stock i_row r true) a c = (O.S r true).1 * a + (O.S r true).2 * c := by
    unfold weight; rw [← hO.hS r true]; rfl
  have hn8 : g.n < 8 := by omega
  have hrvec := fun pin => rVec_eq_frame hO hj (n := g.n) (k := g.k) (pin := pin) (h := g.first) hn8
  cases hlen : (hitTab.get g.hitsIdx).length with
  | zero =>
    have hhs : hitTab.get g.hitsIdx = [] := List.eq_nil_of_length_eq_zero hlen
    unfold grouped sparse toNext
    simp only [hhs, hO.hP0, scaleIf_eq, show ¬(0 : Int) < 0 by decide, if_false, Int.toNat_zero,
               nat_add_eq, Nat.add_zero, show Nat.beq 0 2 = false from rfl, Bool.false_eq_true, if_false, hwF]
    unfold resetPairF resetPairT localValOf
    simp only [hlen, if_true]
    by_cases hk4 : Nat.ble 4 g.k = true
    · rw [if_pos hk4, if_pos hk4]
      have hge4 : 4 ≤ g.k := Nat.le_of_ble_eq_true hk4
      rw [(hrvec 0).1 hge4 (by omega)]
      exact walk_len0_reset_alg (aOfProf q.w g) (cOfProf q.w g) (O.S r false).1 (O.S r false).2 (O.S r true).1 (O.S r true).2 Q192
        (encode (transfer q.j g.first g.k 0 0 (F.after d_inc g.n g.k)))
    · rw [if_neg hk4, if_neg hk4]
      have hlt4 : g.k < 4 := by have := Nat.not_le.mp (fun h => hk4 (Nat.ble_eq_true_of_le h)); omega
      rw [hO.hV0 g.n hn8 g.k hlt4 g.first]
      exact walk_len0_local_alg (aOfProf q.w g) (cOfProf q.w g) (O.S r false).1 (O.S r false).2 (O.S r true).1 (O.S r true).2 Q192
        (encode (transfer q.j g.first g.k 0 0 (F.after d_inc g.n g.k)))
  | succ m =>
    cases m with
    | zero =>
      set P1 := if Nat.ble 49 g.hitsIdx = true then O.P1H g.hitsIdx else O.P1NH g.hitsIdx
      have hP : ∀ kc < 7, P1 kc = F.cost d_inc i_row (hitTab.get g.hitsIdx) kc := fun kc hkc => by
        have := hO.hP1 g.hitsIdx hp52 hlen kc hkc
        dsimp only [P1]; cases h49 : Nat.ble 49 g.hitsIdx <;> simp [h49] at this ⊢ <;> exact this
      unfold grouped; dsimp only
      rw [hwF, hwT]
      have hs1 : sparse F q.j i_row g.n g.k g.first d_inc (hitTab.get g.hitsIdx) ⟨1,1,1,0,7⟩ =
          P1 0 * (if Nat.ble 4 (g.k + 1) then rVecPinD bitsY rY d_inc g.n (g.k + 1)
                  else O.V (Nat.add 32 (Nat.add (Nat.shiftLeft g.n 2) (g.k + 1)))) := by
        unfold sparse toNext; simp only [scaleIf_eq, show ¬(1 : Int) < 0 by decide, if_false,
          show (1 : Int).toNat = 1 from rfl, show Nat.beq 1 2 = false from rfl, Bool.false_eq_true, if_false]
        rw [← hP 0 (by decide)]; apply congrArg (Nat.mul _)
        by_cases hk : Nat.ble 4 (g.k + 1) = true
        · rw [if_pos hk, (hrvec 1).2.1 (Nat.le_of_ble_eq_true hk) (by omega)]
        · rw [if_neg hk, hO.hV1 g.n hn8 (g.k + 1) (by have := Nat.not_le.mp (fun h => hk (Nat.ble_eq_true_of_le h)); omega) g.first,
              ← transfer_pin_shift]
      have hs2 : sparse F q.j i_row g.n g.k g.first d_inc (hitTab.get g.hitsIdx) ⟨2,1,2,1,7⟩ =
          P1 1 * (if Nat.ble 4 (g.k + 2) then rVecPinD bitsY rY d_inc g.n (g.k + 2)
                  else O.V (Nat.add 32 (Nat.add (Nat.shiftLeft g.n 2) (g.k + 2)))) := by
        unfold sparse toNext; simp only [scaleIf_eq, show ¬(2 : Int) < 0 by decide, if_false,
          show (2 : Int).toNat = 2 from rfl, show Nat.beq 1 2 = false from rfl, Bool.false_eq_true, if_false]
        rw [← hP 1 (by decide)]; apply congrArg (Nat.mul _)
        by_cases hk : Nat.ble 4 (g.k + 2) = true
        · rw [if_pos hk, (hrvec 2).2.1 (Nat.le_of_ble_eq_true hk) (by omega)]
        · rw [if_neg hk, hO.hV1 g.n hn8 (g.k + 2) (by have := Nat.not_le.mp (fun h => hk (Nat.ble_eq_true_of_le h)); omega) g.first,
              ← transfer_pin_shift]
      have hs3 : sparse F q.j i_row g.n g.k g.first d_inc (hitTab.get g.hitsIdx) ⟨3,1,3,2,7⟩ =
          P1 2 * (if Nat.ble 4 (g.k + 3) then rVecPinD bitsY rY d_inc g.n (g.k + 3)
                  else O.V (Nat.add 32 (Nat.add (Nat.shiftLeft g.n 2) (g.k + 3)))) := by
        unfold sparse toNext; simp only [scaleIf_eq, show ¬(3 : Int) < 0 by decide, if_false,
          show (3 : Int).toNat = 3 from rfl, show Nat.beq 1 2 = false from rfl, Bool.false_eq_true, if_false]
        rw [← hP 2 (by decide)]; apply congrArg (Nat.mul _)
        by_cases hk : Nat.ble 4 (g.k + 3) = true
        · rw [if_pos hk, (hrvec 3).2.1 (Nat.le_of_ble_eq_true hk) (by omega)]
        · rw [if_neg hk, hO.hV1 g.n hn8 (g.k + 3) (by have := Nat.not_le.mp (fun h => hk (Nat.ble_eq_true_of_le h)); omega) g.first,
              ← transfer_pin_shift]
      have hsB : sparse F q.j i_row g.n g.k g.first d_inc (hitTab.get g.hitsIdx) ⟨-2,2,0,3,4⟩ =
          P1 3 * rVecBothD bitsY rY d_inc g.n + P1 4 * rVecTopD bitsY rY d_inc g.n := by
        unfold sparse toNext; simp only [scaleIf_eq, show (-2 : Int) < 0 by decide, if_true, Nat.beq_refl]
        rw [← hP 3 (by decide), ← hP 4 (by decide), (hrvec 0).2.2.1, (hrvec 0).2.2.2.1]; rfl
      have hsT : sparse F q.j i_row g.n g.k g.first d_inc (hitTab.get g.hitsIdx) ⟨-1,2,0,5,6⟩ =
          P1 5 * rVecBothD bitsY rY d_inc g.n + P1 6 * rVecTopD bitsY rY d_inc g.n := by
        unfold sparse toNext; simp only [scaleIf_eq, show (-1 : Int) < 0 by decide, if_true, Nat.beq_refl]
        rw [← hP 5 (by decide), ← hP 6 (by decide), (hrvec 0).2.2.1, (hrvec 0).2.2.2.1]; rfl
      rw [hs1, hs2, hs3, hsB, hsT]
      unfold resetPairF resetPairT localValOf
      simp only [hlen, show (1 : Nat) ≠ 0 by decide, if_false, if_true]
      exact walk_len1_alg (aOfProf q.w g) (cOfProf q.w g) (O.S r false).1 (O.S r false).2 (O.S r true).1 (O.S r true).2
        (P1 0) (P1 1) (P1 2) (P1 3) (P1 4) (P1 5) (P1 6)
        (rVecPinD bitsY rY d_inc g.n (g.k + 1)) (rVecPinD bitsY rY d_inc g.n (g.k + 2)) (rVecPinD bitsY rY d_inc g.n (g.k + 3))
        (rVecBothD bitsY rY d_inc g.n) (rVecTopD bitsY rY d_inc g.n)
        (O.V (Nat.add 32 (Nat.add (Nat.shiftLeft g.n 2) (g.k + 1))))
        (O.V (Nat.add 32 (Nat.add (Nat.shiftLeft g.n 2) (g.k + 2))))
        (O.V (Nat.add 32 (Nat.add (Nat.shiftLeft g.n 2) (g.k + 3))))
        (Nat.ble 4 (g.k + 1)) (Nat.ble 4 (g.k + 2)) (Nat.ble 4 (g.k + 3))
    | succ m =>
      have hlen2 : 2 ≤ (hitTab.get g.hitsIdx).length := by omega
      set P2 := if Nat.ble 49 g.hitsIdx = true then O.P2H g.hitsIdx else O.P2NH g.hitsIdx
      have hP : ∀ kc < 7, P2 kc = F.cost d_inc i_row (hitTab.get g.hitsIdx) kc := fun kc hkc => by
        have := hO.hP2 g.hitsIdx hp52 hlen2 kc hkc
        dsimp only [P2]; cases h49 : Nat.ble 49 g.hitsIdx <;> simp [h49] at this ⊢ <;> exact this
      unfold grouped; dsimp only
      rw [hwF, hwT]
      have h0 := recAtTag_eq bitsY rY d_inc g.n (ti := 0) (by decide)
      dsimp only at h0
      have hPin : ∀ pin, rVecPinD bitsY rY d_inc g.n (g.k + pin) =
          encode (transfer q.j g.first g.k 1 pin (F.after d_inc g.n (Nat.add g.k 4))) := fun pin => by
        unfold rVecPinD; rw [bindN_eq, bindN_eq, nat_add_eq, Nat.zero_add,
          hO.hReset g.n hn8 (Nat.add g.k 4) (by change 4 ≤ g.k + 4; omega) (by change g.k + 4 < 16; omega), h0]
        exact recToVecPin_eq bitsY _ q.j g.first g.k pin hj
      have hsA : sparse F q.j i_row g.n g.k g.first d_inc (hitTab.get g.hitsIdx) ⟨4,1,2*(m+2),0,7⟩ =
          P2 0 * rVecPinD bitsY rY d_inc g.n (g.k + 2 * (m + 2)) := by
        unfold sparse toNext; simp only [scaleIf_eq, show ¬(4 : Int) < 0 by decide, if_false,
          show (4 : Int).toNat = 4 from rfl, show Nat.beq 1 2 = false from rfl, Bool.false_eq_true, if_false]
        rw [← hP 0 (by decide), hPin (2 * (m + 2))]; rfl
      have hsB : sparse F q.j i_row g.n g.k g.first d_inc (hitTab.get g.hitsIdx) ⟨4,1,3*(m+2),1,7⟩ =
          P2 1 * rVecPinD bitsY rY d_inc g.n (g.k + 3 * (m + 2)) := by
        unfold sparse toNext; simp only [scaleIf_eq, show ¬(4 : Int) < 0 by decide, if_false,
          show (4 : Int).toNat = 4 from rfl, show Nat.beq 1 2 = false from rfl, Bool.false_eq_true, if_false]
        rw [← hP 1 (by decide), hPin (3 * (m + 2))]; rfl
      have hsC : sparse F q.j i_row g.n g.k g.first d_inc (hitTab.get g.hitsIdx) ⟨-1,3,0,2,7⟩ =
          P2 2 * rVecCutD bitsY rY d_inc g.n := by
        unfold sparse toNext; simp only [scaleIf_eq, show (-1 : Int) < 0 by decide, if_true,
          show Nat.beq 3 2 = false from rfl, Bool.false_eq_true, if_false]
        rw [← hP 2 (by decide), (hrvec 0).2.2.2.2]; rfl
      rw [hsA, hsB, hsC]
      unfold resetPairF resetPairT localValOf
      simp only [hlen, show m + 2 ≠ 0 by omega, show m + 2 ≠ 1 by omega, if_false]
      exact walk_len2_alg (aOfProf q.w g) (cOfProf q.w g) (O.S r false).1 (O.S r false).2 (O.S r true).1 (O.S r true).2
        (P2 0) (P2 1) (P2 2) (rVecPinD bitsY rY d_inc g.n (g.k + 2 * (m + 2)))
        (rVecPinD bitsY rY d_inc g.n (g.k + 3 * (m + 2))) (rVecCutD bitsY rY d_inc g.n)

theorem rVec_lt_4723 {bitsY : Nat} (hb15 : 15 ≤ bitsY) (hb16 : bitsY ≤ 16) (rY : Tab Nat) (d_inc : Bool) (n : Nat) :
    (∀ k ≤ 28, rVecNoneD bitsY rY d_inc n k < 2 ^ 4723) ∧
    (∀ p ≤ 28, rVecPinD  bitsY rY d_inc n p < 2 ^ 4723) ∧
    (rVecBothD bitsY rY d_inc n < 2 ^ 4723) ∧
    (rVecTopD  bitsY rY d_inc n < 2 ^ 4723) ∧
    (rVecCutD  bitsY rY d_inc n < 2 ^ 4723) := by
  refine ⟨fun k hk => ?_, fun p hp => ?_, ?_, ?_, ?_⟩
  · unfold rVecNoneD; rw [bindN_eq, bindN_eq, nat_add_eq, Nat.zero_add]; exact recToVecNone_lt hb15 hb16 hk
  · unfold rVecPinD;  rw [bindN_eq, bindN_eq, nat_add_eq, Nat.zero_add]; exact recToVecPin_lt  hb15 hb16 hp
  · unfold rVecBothD; rw [bindN_eq, bindN_eq, nat_add_eq, Nat.zero_add]; exact recToVecBoth_lt hb15 hb16
  · unfold rVecTopD;  rw [bindN_eq, bindN_eq, nat_add_eq, Nat.zero_add]; exact recToVecTop_lt  hb15 hb16
  · unfold rVecCutD;  rw [bindN_eq, bindN_eq, nat_add_eq, Nat.zero_add]; exact recToVecCut_lt  hb15 hb16

theorem reset_local_bounds {q : Stage} {bitsY : Nat} {rY : Tab Nat} {i_row : Nat} {d_inc : Bool}
    {F : Frame} {O : Oracle} (hO : OracleMatches q bitsY rY i_row d_inc F O)
    (hb15 : 15 ≤ bitsY) (hb16 : bitsY ≤ 16)
    (g : GridProfile) (hnk : g.n + g.k ≤ 6) (hp52 : g.hitsIdx < 52)
    (hlen7 : (hitTab.get g.hitsIdx).length ≤ 7) (ha : aOfProf q.w g < 2 ^ 385) :
    (resetPairF O q.w bitsY rY d_inc g).1 < 2 ^ 5698 ∧
    (resetPairT O q.w bitsY rY d_inc g).1 < 2 ^ 5698 ∧
    localLoOf O q.w g < 2 ^ 974 := by
  have hrv := rVec_lt_4723 hb15 hb16 rY d_inc g.n
  have hQ : Q192 < 2 ^ 587 := by
    unfold Q192; exact Nat.pow_lt_pow_right (by decide) (by decide)
  have hP1 : ∀ kc < 7, (if Nat.ble 49 g.hitsIdx = true then O.P1H g.hitsIdx else O.P1NH g.hitsIdx) kc < 2 ^ 587 := fun kc hkc => by
    have := hO.hP_lt g.hitsIdx hp52 kc hkc; split <;> [exact this.2.1; exact this.1]
  have hP2 : ∀ kc < 7, (if Nat.ble 49 g.hitsIdx = true then O.P2H g.hitsIdx else O.P2NH g.hitsIdx) kc < 2 ^ 587 := fun kc hkc => by
    have := hO.hP_lt g.hitsIdx hp52 kc hkc; split <;> [exact this.2.2.2; exact this.2.2.1]
  have hmul_term : ∀ p v, p < 2 ^ 587 → v < 2 ^ 4723 → p * v < 2 ^ 5310 := fun p v hp hv => by
    calc p * v < 2 ^ 587 * 2 ^ 4723 := Nat.mul_lt_mul_of_lt_of_lt hp hv
      _ = 2 ^ 5310 := by rw [← Nat.pow_add]
  have hmul_a : ∀ tot, tot < 5 * 2 ^ 5310 → aOfProf q.w g * tot < 2 ^ 5698 := fun tot htot => by
    have h1 : tot < 2 ^ 5313 := by
      have h58 : 5 * 2 ^ 5310 ≤ 8 * 2 ^ 5310 := Nat.mul_le_mul_right _ (by decide)
      have h8 : 8 * 2 ^ 5310 = 2 ^ 5313 := by change 2 ^ 3 * 2 ^ 5310 = 2 ^ 5313; rw [← Nat.pow_add]
      exact Nat.lt_of_lt_of_le htot (h8 ▸ h58)
    calc aOfProf q.w g * tot < 2 ^ 385 * 2 ^ 5313 := Nat.mul_lt_mul_of_lt_of_lt ha h1
      _ = 2 ^ 5698 := by rw [← Nat.pow_add]
  have h5_of_1 : ∀ x, x < 2 ^ 5310 → x < 5 * 2 ^ 5310 := fun x hx =>
    Nat.lt_of_lt_of_le hx (by rw [← Nat.one_mul (2 ^ 5310)]; exact Nat.mul_le_mul_right _ (by decide))
  have h5_of_2 : ∀ x y, x < 2 ^ 5310 → y < 2 ^ 5310 → x + y < 5 * 2 ^ 5310 := fun x y hx hy => by
    have h2 : x + y < 2 * 2 ^ 5310 := by rw [Nat.two_mul]; exact Nat.add_lt_add hx hy
    exact Nat.lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ (by decide))
  have h5_of_5 : ∀ a b c d e, a < 2 ^ 5310 → b < 2 ^ 5310 → c < 2 ^ 5310 → d < 2 ^ 5310 → e < 2 ^ 5310 →
      a + b + c + d + e < 5 * 2 ^ 5310 := fun a b c d e h1 h2 h3 h4 h5 => by
    have hab : a + b < 2 * 2 ^ 5310 := by rw [Nat.two_mul]; exact Nat.add_lt_add h1 h2
    have habc : a + b + c < 3 * 2 ^ 5310 := by
      have := Nat.add_lt_add hab h3; rwa [← Nat.succ_mul] at this
    have habcd : a + b + c + d < 4 * 2 ^ 5310 := by
      have := Nat.add_lt_add habc h4; rwa [← Nat.succ_mul] at this
    have := Nat.add_lt_add habcd h5; rwa [← Nat.succ_mul] at this
  have hloc_term : ∀ p, p < 2 ^ 587 → p * aOfProf q.w g < 2 ^ 972 := fun p hp => by
    calc p * aOfProf q.w g < 2 ^ 587 * 2 ^ 385 := Nat.mul_lt_mul_of_lt_of_lt hp ha
      _ = 2 ^ 972 := by rw [← Nat.pow_add]
  have hloc_3 : ∀ x y z, x < 2 ^ 972 → y < 2 ^ 972 → z < 2 ^ 972 → x + y + z < 2 ^ 974 := fun x y z hx hy hz => by
    have hxy : x + y < 2 * 2 ^ 972 := by rw [Nat.two_mul]; exact Nat.add_lt_add hx hy
    have hxyz : x + y + z < 3 * 2 ^ 972 := by have := Nat.add_lt_add hxy hz; rwa [← Nat.succ_mul] at this
    have h34 : 3 * 2 ^ 972 ≤ 4 * 2 ^ 972 := Nat.mul_le_mul_right _ (by decide)
    have h4 : 4 * 2 ^ 972 = 2 ^ 974 := by change 2 ^ 2 * 2 ^ 972 = 2 ^ 974; rw [← Nat.pow_add]
    exact Nat.lt_of_lt_of_le hxyz (h4 ▸ h34)
  unfold resetPairF resetPairT localLoOf
  cases hlen : (hitTab.get g.hitsIdx).length with
  | zero =>
    simp only [if_true]
    refine ⟨?_, Nat.two_pow_pos 5698, ?_⟩
    · split
      · exact hmul_a _ (h5_of_1 _ (hmul_term _ _ hQ (hrv.1 g.k (by omega))))
      · exact Nat.two_pow_pos 5698
    · split
      · exact Nat.two_pow_pos 974
      · exact Nat.lt_trans (hloc_term _ hQ) (Nat.pow_lt_pow_right (by decide) (by decide))
  | succ m =>
    cases m with
    | zero =>
      simp only [show (1 : Nat) ≠ 0 by decide, if_false, if_true]
      have hb_ite : ∀ (c : Bool) (x : Nat), x < 2 ^ 5310 → (if c = true then x else 0) < 2 ^ 5310 := fun c x hx => by
        cases c <;> [exact Nat.two_pow_pos 5310; exact hx]
      have hbl_ite : ∀ (c : Bool) (x : Nat), x < 2 ^ 972 → (if c = true then 0 else x) < 2 ^ 972 := fun c x hx => by
        cases c <;> [exact hx; exact Nat.two_pow_pos 972]
      refine ⟨hmul_a _ (h5_of_5 _ _ _ _ _
                (hb_ite _ _ (hmul_term _ _ (hP1 0 (by decide)) (hrv.2.1 _ (by omega))))
                (hb_ite _ _ (hmul_term _ _ (hP1 1 (by decide)) (hrv.2.1 _ (by omega))))
                (hb_ite _ _ (hmul_term _ _ (hP1 2 (by decide)) (hrv.2.1 _ (by omega))))
                (hmul_term _ _ (hP1 3 (by decide)) hrv.2.2.1)
                (hmul_term _ _ (hP1 4 (by decide)) hrv.2.2.2.1)),
              hmul_a _ (h5_of_2 _ _
                (hmul_term _ _ (hP1 5 (by decide)) hrv.2.2.1)
                (hmul_term _ _ (hP1 6 (by decide)) hrv.2.2.2.1)),
              hloc_3 _ _ _
                (hbl_ite _ _ (hloc_term _ (hP1 0 (by decide))))
                (hbl_ite _ _ (hloc_term _ (hP1 1 (by decide))))
                (hbl_ite _ _ (hloc_term _ (hP1 2 (by decide))))⟩
    | succ m =>
      simp only [show m + 2 ≠ 0 by omega, show m + 2 ≠ 1 by omega, if_false]
      refine ⟨hmul_a _ (h5_of_2 _ _
                (hmul_term _ _ (hP2 0 (by decide)) (hrv.2.1 _ (by omega)))
                (hmul_term _ _ (hP2 1 (by decide)) (hrv.2.1 _ (by omega)))),
              hmul_a _ (h5_of_1 _ (hmul_term _ _ (hP2 2 (by decide)) hrv.2.2.2.2)),
              Nat.two_pow_pos 974⟩

-- Packed linear sum helpers for `addBlockLen0`, `addBlockLen1`, `addBlockLen2`
theorem packMAC_eq (a c v : Nat) :
    packMAC a c v = a * v + (c * v) * 2 ^ 5760 := by
  unfold packMAC
  change (a + Nat.shiftLeft c 5760) * v = _
  rw [shiftLeft_eq_mul, Nat.add_mul, Nat.mul_right_comm c _ v]

theorem mul_packMAC (p a c v : Nat) :
    p * packMAC a c v = p * (a * v) + (p * (c * v)) * 2 ^ 5760 := by
  rw [packMAC_eq, Nat.mul_add, ← Nat.mul_assoc p (c * v)]

theorem ite_mul_packMAC (b : Bool) (p a c v : Nat) :
    (if b = true then p * packMAC a c v else 0) =
      (if b = true then a * (p * v) else 0) + (if b = true then c * (p * v) else 0) * 2 ^ 5760 := by
  cases b
  · simp
  · simp only [if_true]
    rw [mul_packMAC, Nat.mul_left_comm p a v, Nat.mul_left_comm p c v]

theorem addBlockLen1Aux_cons (clear_t : Bool) (k vP1 vP2 vP3 vBoth vTop p len a c : Nat)
    (rest : BEntry) (t0 : MTree) :
    addBlockLen1Aux clear_t k vP1 vP2 vP3 vBoth vTop (.cons p len a c rest) t0 =
      addBlockLen1Aux clear_t k vP1 vP2 vP3 vBoth vTop rest
        (Bool.rec
          (let a0 := Bool.rec t0 (addMTreePK p 0 (packMAC a c vP1) t0) (Nat.ble 4 (Nat.add k 1))
           let a1 := Bool.rec a0 (addMTreePK p 1 (packMAC a c vP2) a0) (Nat.ble 4 (Nat.add k 2))
           let a2 := Bool.rec a1 (addMTreePK p 2 (packMAC a c vP3) a1) (Nat.ble 4 (Nat.add k 3))
           let a3 := addMTreePK p 3 (packMAC a c vBoth) a2
           addMTreePK p 4 (packMAC a c vTop) a3)
          (addMTreePK p 6 (packMAC a c vTop) (addMTreePK p 5 (packMAC a c vBoth) t0))
          clear_t) := rfl

theorem addBlockLen1Aux_spec (P : Nat → Nat → Nat) (clear_t : Bool) (k vP1 vP2 vP3 vBoth vTop : Nat)
    (es : BEntry) (t0 : MTree) (ht0 : MTreeOk t0)
    (hes : bentryAll (fun p _ _ _ => p < 52) es) :
    MTreeOk (addBlockLen1Aux clear_t k vP1 vP2 vP3 vBoth vTop es t0) ∧
    evalMTree P (addBlockLen1Aux clear_t k vP1 vP2 vP3 vBoth vTop es t0) =
      evalMTree P t0 + bentrySum (fun p _ a c =>
        if clear_t then
          P p 5 * packMAC a c vBoth + P p 6 * packMAC a c vTop
        else
          (if Nat.ble 4 (k + 1) then P p 0 * packMAC a c vP1 else 0) +
          (if Nat.ble 4 (k + 2) then P p 1 * packMAC a c vP2 else 0) +
          (if Nat.ble 4 (k + 3) then P p 2 * packMAC a c vP3 else 0) +
          P p 3 * packMAC a c vBoth + P p 4 * packMAC a c vTop) es := by
  induction es generalizing t0 with
  | nil => exact ⟨ht0, by simp [addBlockLen1Aux, bentrySum]⟩
  | cons p len a c rest ih =>
    obtain ⟨hp, hrest⟩ := hes
    rw [addBlockLen1Aux_cons]
    cases clear_t with
    | true =>
      dsimp only
      have ht1 := addMTreePK_ok (kc := 5) (mac := packMAC a c vBoth) hp (by decide) ht0
      have ht2 := addMTreePK_ok (kc := 6) (mac := packMAC a c vTop) hp (by decide) ht1
      obtain ⟨hok, hev⟩ := ih _ ht2 hrest
      refine ⟨hok, ?_⟩
      rw [hev, evalMTree_addMTreePK P hp (by decide) ht1, evalMTree_addMTreePK P hp (by decide) ht0, bentrySum]
      simp only [if_true, Nat.add_assoc]
    | false =>
      dsimp only
      have step_ok : ∀ (c : Bool) (kc mac : Nat) (t : MTree), kc < 7 → MTreeOk t →
          MTreeOk (Bool.rec t (addMTreePK p kc mac t) c) ∧
          evalMTree P (Bool.rec t (addMTreePK p kc mac t) c) =
            evalMTree P t + (if c = true then P p kc * mac else 0) := fun c kc mac t hkc ht => by
        cases c with
        | false => exact ⟨ht, by simp⟩
        | true => exact ⟨addMTreePK_ok hp hkc ht, by simp [evalMTree_addMTreePK P hp hkc ht]⟩
      obtain ⟨ha0_ok, ha0_ev⟩ := step_ok (Nat.ble 4 (Nat.add k 1)) 0 (packMAC a c vP1) t0 (by decide) ht0
      obtain ⟨ha1_ok, ha1_ev⟩ := step_ok (Nat.ble 4 (Nat.add k 2)) 1 (packMAC a c vP2) _ (by decide) ha0_ok
      obtain ⟨ha2_ok, ha2_ev⟩ := step_ok (Nat.ble 4 (Nat.add k 3)) 2 (packMAC a c vP3) _ (by decide) ha1_ok
      have ha3_ok := addMTreePK_ok (kc := 3) (mac := packMAC a c vBoth) hp (by decide) ha2_ok
      have ha4_ok := addMTreePK_ok (kc := 4) (mac := packMAC a c vTop) hp (by decide) ha3_ok
      obtain ⟨hok, hev⟩ := ih _ ha4_ok hrest
      refine ⟨hok, ?_⟩
      rw [hev, evalMTree_addMTreePK P hp (by decide) ha3_ok, evalMTree_addMTreePK P hp (by decide) ha2_ok,
          ha2_ev, ha1_ev, ha0_ev, bentrySum]
      simp only [Bool.false_eq_true, if_false, nat_add_eq, Nat.add_assoc]

theorem addBlockLen2Aux_cons (plan : Plan) (d_row : Bool) (i_row k_slice : Nat)
    (clear_t : Bool) (bits : Nat) (rY : Tab Nat) (d_inc : Bool) (n k s vCut p len a c : Nat)
    (rest : BEntry) (t0 : MTree) :
    addBlockLen2Aux plan d_row i_row k_slice clear_t bits rY d_inc n k s vCut (.cons p len a c rest) t0 =
      Bool.rec (addBlockLen2Aux plan d_row i_row k_slice clear_t bits rY d_inc n k s vCut rest t0)
        (addBlockLen2Aux plan d_row i_row k_slice clear_t bits rY d_inc n k s vCut rest
          (Bool.rec
            (bindN (rVecPinD bits rY d_inc n (Nat.add k (Nat.mul 2 len))) fun v0 =>
             bindN (rVecPinD bits rY d_inc n (Nat.add k (Nat.mul 3 len))) fun v1 =>
               addMTreePK p 1 (packMAC a c v1) (addMTreePK p 0 (packMAC a c v0) t0))
            (addMTreePK p 2 (packMAC a c vCut) t0)
            clear_t))
        (Nat.beq (sliceOfLen plan d_row i_row s len) k_slice) := rfl

theorem addBlockLen2Aux_cons_match_true (plan : Plan) (d_row : Bool) (i_row k_slice : Nat)
    (bits : Nat) (rY : Tab Nat) (d_inc : Bool) (n k s vCut p len a c : Nat)
    (rest : BEntry) (t0 : MTree) (h : Nat.beq (sliceOfLen plan d_row i_row s len) k_slice = true) :
    addBlockLen2Aux plan d_row i_row k_slice true bits rY d_inc n k s vCut (.cons p len a c rest) t0 =
      addBlockLen2Aux plan d_row i_row k_slice true bits rY d_inc n k s vCut rest
        (addMTreePK p 2 (packMAC a c vCut) t0) := by
  rw [addBlockLen2Aux_cons, h]

theorem addBlockLen2Aux_cons_match_false (plan : Plan) (d_row : Bool) (i_row k_slice : Nat)
    (bits : Nat) (rY : Tab Nat) (d_inc : Bool) (n k s vCut p len a c : Nat)
    (rest : BEntry) (t0 : MTree) (h : Nat.beq (sliceOfLen plan d_row i_row s len) k_slice = true) :
    addBlockLen2Aux plan d_row i_row k_slice false bits rY d_inc n k s vCut (.cons p len a c rest) t0 =
      addBlockLen2Aux plan d_row i_row k_slice false bits rY d_inc n k s vCut rest
        (addMTreePK p 1 (packMAC a c (rVecPinD bits rY d_inc n (Nat.add k (Nat.mul 3 len))))
          (addMTreePK p 0 (packMAC a c (rVecPinD bits rY d_inc n (Nat.add k (Nat.mul 2 len)))) t0)) := by
  rw [addBlockLen2Aux_cons, h]
  exact congrArg (addBlockLen2Aux plan d_row i_row k_slice false bits rY d_inc n k s vCut rest)
    (by dsimp only; rw [bindN_eq, bindN_eq])

theorem addBlockLen2Aux_cons_nomatch (plan : Plan) (d_row : Bool) (i_row k_slice : Nat)
    (clear_t : Bool) (bits : Nat) (rY : Tab Nat) (d_inc : Bool) (n k s vCut p len a c : Nat)
    (rest : BEntry) (t0 : MTree) (h : Nat.beq (sliceOfLen plan d_row i_row s len) k_slice = false) :
    addBlockLen2Aux plan d_row i_row k_slice clear_t bits rY d_inc n k s vCut (.cons p len a c rest) t0 =
      addBlockLen2Aux plan d_row i_row k_slice clear_t bits rY d_inc n k s vCut rest t0 := by
  rw [addBlockLen2Aux_cons, h]

theorem addBlockLen2Aux_spec (P : Nat → Nat → Nat) (plan : Plan) (d_row : Bool) (i_row k_slice : Nat)
    (clear_t : Bool) (bits : Nat) (rY : Tab Nat) (d_inc : Bool) (n k s vCut : Nat)
    (es : BEntry) (t0 : MTree) (ht0 : MTreeOk t0)
    (hes : bentryAll (fun p _ _ _ => p < 52) es) :
    MTreeOk (addBlockLen2Aux plan d_row i_row k_slice clear_t bits rY d_inc n k s vCut es t0) ∧
    evalMTree P (addBlockLen2Aux plan d_row i_row k_slice clear_t bits rY d_inc n k s vCut es t0) =
      evalMTree P t0 + bentrySum (fun p len a c =>
        if Nat.beq (sliceOfLen plan d_row i_row s len) k_slice = true then
          if clear_t then P p 2 * packMAC a c vCut
          else P p 0 * packMAC a c (rVecPinD bits rY d_inc n (Nat.add k (Nat.mul 2 len))) +
               P p 1 * packMAC a c (rVecPinD bits rY d_inc n (Nat.add k (Nat.mul 3 len)))
        else 0) es := by
  cases clear_t with
  | true =>
    induction es generalizing t0 with
    | nil => exact ⟨ht0, by simp [addBlockLen2Aux, bentrySum]⟩
    | cons p len a c rest ih =>
      obtain ⟨hp, hrest⟩ := hes
      cases hmat : Nat.beq (sliceOfLen plan d_row i_row s len) k_slice with
      | true =>
        rw [addBlockLen2Aux_cons_match_true plan d_row i_row k_slice bits rY d_inc n k s vCut p len a c rest t0 hmat]
        have ht1 := addMTreePK_ok (kc := 2) (mac := packMAC a c vCut) hp (by decide) ht0
        obtain ⟨hok, hev⟩ := ih _ ht1 hrest
        refine ⟨hok, ?_⟩
        rw [hev, evalMTree_addMTreePK P hp (by decide) ht0, bentrySum, hmat, if_pos rfl, if_pos rfl, Nat.add_assoc]
      | false =>
        rw [addBlockLen2Aux_cons_nomatch plan d_row i_row k_slice true bits rY d_inc n k s vCut p len a c rest t0 hmat]
        obtain ⟨hok, hev⟩ := ih t0 ht0 hrest
        refine ⟨hok, ?_⟩
        rw [hev, bentrySum, hmat, if_neg Bool.false_ne_true, Nat.zero_add]
  | false =>
    induction es generalizing t0 with
    | nil => exact ⟨ht0, by simp [addBlockLen2Aux, bentrySum]⟩
    | cons p len a c rest ih =>
      obtain ⟨hp, hrest⟩ := hes
      cases hmat : Nat.beq (sliceOfLen plan d_row i_row s len) k_slice with
      | true =>
        rw [addBlockLen2Aux_cons_match_false plan d_row i_row k_slice bits rY d_inc n k s vCut p len a c rest t0 hmat]
        have ht1 := addMTreePK_ok (kc := 0) (mac := packMAC a c (rVecPinD bits rY d_inc n (Nat.add k (Nat.mul 2 len)))) hp (by decide) ht0
        have ht2 := addMTreePK_ok (kc := 1) (mac := packMAC a c (rVecPinD bits rY d_inc n (Nat.add k (Nat.mul 3 len)))) hp (by decide) ht1
        obtain ⟨hok, hev⟩ := ih _ ht2 hrest
        refine ⟨hok, ?_⟩
        rw [hev, evalMTree_addMTreePK P hp (by decide) ht1, evalMTree_addMTreePK P hp (by decide) ht0,
            bentrySum, hmat, if_pos rfl, if_neg Bool.false_ne_true]
        simp only [Nat.add_assoc]
      | false =>
        rw [addBlockLen2Aux_cons_nomatch plan d_row i_row k_slice false bits rY d_inc n k s vCut p len a c rest t0 hmat]
        obtain ⟨hok, hev⟩ := ih t0 ht0 hrest
        refine ⟨hok, ?_⟩
        rw [hev, bentrySum, hmat, if_neg Bool.false_ne_true, Nat.zero_add]

theorem foldBlocksS_linear {α : Type} (s : Nat) (g : Nat → Nat → Nat) (f : Nat → Nat → α → α)
    (eval : α → Nat) (init : α)
    (hstep : ∀ n k a, n + k = s → eval (f n k a) = eval a + g n k) :
    eval (foldBlocksS s f init) = eval init + foldBlocksS s (fun n k acc => g n k + acc) 0 := by
  match s with
  | 0 => simp [foldBlocksS, hstep 0 0 init rfl]
  | 1 => simp [foldBlocksS, hstep 1 0 _ rfl, hstep 0 1 _ rfl]; ac_rfl
  | 2 => simp [foldBlocksS, hstep 2 0 _ rfl, hstep 1 1 _ rfl, hstep 0 2 _ rfl]; ac_rfl
  | 3 => simp [foldBlocksS, hstep 3 0 _ rfl, hstep 2 1 _ rfl, hstep 1 2 _ rfl, hstep 0 3 _ rfl]; ac_rfl
  | 4 => simp [foldBlocksS, hstep 4 0 _ rfl, hstep 3 1 _ rfl, hstep 2 2 _ rfl, hstep 1 3 _ rfl, hstep 0 4 _ rfl]; ac_rfl
  | 5 => simp [foldBlocksS, hstep 5 0 _ rfl, hstep 4 1 _ rfl, hstep 3 2 _ rfl, hstep 2 3 _ rfl, hstep 1 4 _ rfl, hstep 0 5 _ rfl]; ac_rfl
  | 6 => simp [foldBlocksS, hstep 6 0 _ rfl, hstep 5 1 _ rfl, hstep 4 2 _ rfl, hstep 3 3 _ rfl, hstep 2 4 _ rfl, hstep 1 5 _ rfl, hstep 0 6 _ rfl]; ac_rfl
  | _ + 7 => simp [foldBlocksS]

theorem foldBlocksS_ok (s : Nat) (f : Nat → Nat → MTree → MTree) (init : MTree)
    (hinit : MTreeOk init) (hstep : ∀ n k t, n + k = s → MTreeOk t → MTreeOk (f n k t)) :
    MTreeOk (foldBlocksS s f init) := by
  match s with
  | 0 => exact hstep 0 0 _ rfl hinit
  | 1 => exact hstep 0 1 _ rfl (hstep 1 0 _ rfl hinit)
  | 2 => exact hstep 0 2 _ rfl (hstep 1 1 _ rfl (hstep 2 0 _ rfl hinit))
  | 3 => exact hstep 0 3 _ rfl (hstep 1 2 _ rfl (hstep 2 1 _ rfl (hstep 3 0 _ rfl hinit)))
  | 4 => exact hstep 0 4 _ rfl (hstep 1 3 _ rfl (hstep 2 2 _ rfl (hstep 3 1 _ rfl (hstep 4 0 _ rfl hinit))))
  | 5 => exact hstep 0 5 _ rfl (hstep 1 4 _ rfl (hstep 2 3 _ rfl (hstep 3 2 _ rfl (hstep 4 1 _ rfl (hstep 5 0 _ rfl hinit)))))
  | 6 => exact hstep 0 6 _ rfl (hstep 1 5 _ rfl (hstep 2 4 _ rfl (hstep 3 3 _ rfl (hstep 4 2 _ rfl (hstep 5 1 _ rfl (hstep 6 0 _ rfl hinit))))))
  | _ + 7 => exact hinit

theorem foldBlocksS_add (s : Nat) (g1 g2 : Nat → Nat → Nat) :
    foldBlocksS s (fun n k acc => (g1 n k + g2 n k) + acc) 0 =
      foldBlocksS s (fun n k acc => g1 n k + acc) 0 + foldBlocksS s (fun n k acc => g2 n k + acc) 0 := by
  match s with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp only [foldBlocksS]; ac_rfl
  | _ + 7 => rfl

theorem foldBlocksS_mul (s c : Nat) (g : Nat → Nat → Nat) :
    foldBlocksS s (fun n k acc => c * g n k + acc) 0 =
      c * foldBlocksS s (fun n k acc => g n k + acc) 0 := by
  match s with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp only [foldBlocksS, Nat.mul_add, Nat.mul_zero]
  | _ + 7 => simp [foldBlocksS]

theorem foldBlocksS_congr (s : Nat) {g1 g2 : Nat → Nat → Nat}
    (h : ∀ n k, n + k = s → g1 n k = g2 n k) :
    foldBlocksS s (fun n k acc => g1 n k + acc) 0 = foldBlocksS s (fun n k acc => g2 n k + acc) 0 := by
  match s with
  | 0 => simp [foldBlocksS, h 0 0 rfl]
  | 1 => simp [foldBlocksS, h 1 0 rfl, h 0 1 rfl]
  | 2 => simp [foldBlocksS, h 2 0 rfl, h 1 1 rfl, h 0 2 rfl]
  | 3 => simp [foldBlocksS, h 3 0 rfl, h 2 1 rfl, h 1 2 rfl, h 0 3 rfl]
  | 4 => simp [foldBlocksS, h 4 0 rfl, h 3 1 rfl, h 2 2 rfl, h 1 3 rfl, h 0 4 rfl]
  | 5 => simp [foldBlocksS, h 5 0 rfl, h 4 1 rfl, h 3 2 rfl, h 2 3 rfl, h 1 4 rfl, h 0 5 rfl]
  | 6 => simp [foldBlocksS, h 6 0 rfl, h 5 1 rfl, h 4 2 rfl, h 3 3 rfl, h 2 4 rfl, h 1 5 rfl, h 0 6 rfl]
  | _ + 7 => rfl

theorem foldBlocksS_ok_linear (s : Nat) (hs : s ≤ 6) (P : Nat → Nat → Nat)
    (g : Nat → Nat → Nat) (f : Nat → Nat → MTree → MTree) (init : MTree) (hinit : MTreeOk init)
    (hstep : ∀ n k t, n + k = s → MTreeOk t → MTreeOk (f n k t) ∧ evalMTree P (f n k t) = evalMTree P t + g n k) :
    evalMTree P (foldBlocksS s f init) = evalMTree P init + foldBlocksS s (fun n k acc => g n k + acc) 0 := by
  match s with
  | 0 => simp only [foldBlocksS, Nat.add_zero]; exact (hstep 0 0 init rfl hinit).2
  | 1 =>
    simp only [foldBlocksS, Nat.add_zero]
    have h0 := hstep 1 0 init rfl hinit; have h1 := hstep 0 1 _ rfl h0.1
    rw [h1.2, h0.2]; ac_rfl
  | 2 =>
    simp only [foldBlocksS, Nat.add_zero]
    have h0 := hstep 2 0 init rfl hinit; have h1 := hstep 1 1 _ rfl h0.1; have h2 := hstep 0 2 _ rfl h1.1
    rw [h2.2, h1.2, h0.2]; ac_rfl
  | 3 =>
    simp only [foldBlocksS, Nat.add_zero]
    have h0 := hstep 3 0 init rfl hinit; have h1 := hstep 2 1 _ rfl h0.1; have h2 := hstep 1 2 _ rfl h1.1; have h3 := hstep 0 3 _ rfl h2.1
    rw [h3.2, h2.2, h1.2, h0.2]; ac_rfl
  | 4 =>
    simp only [foldBlocksS, Nat.add_zero]
    have h0 := hstep 4 0 init rfl hinit; have h1 := hstep 3 1 _ rfl h0.1; have h2 := hstep 2 2 _ rfl h1.1; have h3 := hstep 1 3 _ rfl h2.1; have h4 := hstep 0 4 _ rfl h3.1
    rw [h4.2, h3.2, h2.2, h1.2, h0.2]; ac_rfl
  | 5 =>
    simp only [foldBlocksS, Nat.add_zero]
    have h0 := hstep 5 0 init rfl hinit; have h1 := hstep 4 1 _ rfl h0.1; have h2 := hstep 3 2 _ rfl h1.1; have h3 := hstep 2 3 _ rfl h2.1; have h4 := hstep 1 4 _ rfl h3.1; have h5 := hstep 0 5 _ rfl h4.1
    rw [h5.2, h4.2, h3.2, h2.2, h1.2, h0.2]; ac_rfl
  | 6 =>
    simp only [foldBlocksS, Nat.add_zero]
    have h0 := hstep 6 0 init rfl hinit; have h1 := hstep 5 1 _ rfl h0.1; have h2 := hstep 4 2 _ rfl h1.1; have h3 := hstep 3 3 _ rfl h2.1; have h4 := hstep 2 4 _ rfl h3.1; have h5 := hstep 1 5 _ rfl h4.1; have h6 := hstep 0 6 _ rfl h5.1
    rw [h6.2, h5.2, h4.2, h3.2, h2.2, h1.2, h0.2]; ac_rfl
  | _ + 7 => omega

theorem foldBlocksS_lt (s B : Nat) (hs : s ≤ 6) {g : Nat → Nat → Nat}
    (h : ∀ n k, n + k = s → g n k < B) (hB : 0 < B) :
    foldBlocksS s (fun n k acc => g n k + acc) 0 < 7 * B := by
  have h1 : ∀ a b c : Nat, a < B → b < c * B → a + b < (c + 1) * B := fun a b c ha hb => by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (c * B)]; exact Nat.add_lt_add ha hb
  have hle : ∀ c, c ≤ 7 → c * B ≤ 7 * B := fun c hc => Nat.mul_le_mul_right B hc
  match s with
  | 0 =>
    simp only [foldBlocksS, Nat.add_zero]
    exact Nat.lt_of_lt_of_le (show g 0 0 < 1 * B by simpa using h 0 0 rfl) (hle 1 (by decide))
  | 1 => simp only [foldBlocksS, Nat.add_zero]; exact Nat.lt_of_lt_of_le (h1 _ _ 1 (h 0 1 rfl) (by rw [Nat.one_mul]; exact h 1 0 rfl)) (hle 2 (by decide))
  | 2 => simp only [foldBlocksS, Nat.add_zero]; exact Nat.lt_of_lt_of_le (h1 _ _ 2 (h 0 2 rfl) (h1 _ _ 1 (h 1 1 rfl) (by rw [Nat.one_mul]; exact h 2 0 rfl))) (hle 3 (by decide))
  | 3 => simp only [foldBlocksS, Nat.add_zero]; exact Nat.lt_of_lt_of_le (h1 _ _ 3 (h 0 3 rfl) (h1 _ _ 2 (h 1 2 rfl) (h1 _ _ 1 (h 2 1 rfl) (by rw [Nat.one_mul]; exact h 3 0 rfl)))) (hle 4 (by decide))
  | 4 => simp only [foldBlocksS, Nat.add_zero]; exact Nat.lt_of_lt_of_le (h1 _ _ 4 (h 0 4 rfl) (h1 _ _ 3 (h 1 3 rfl) (h1 _ _ 2 (h 2 2 rfl) (h1 _ _ 1 (h 3 1 rfl) (by rw [Nat.one_mul]; exact h 4 0 rfl))))) (hle 5 (by decide))
  | 5 => simp only [foldBlocksS, Nat.add_zero]; exact Nat.lt_of_lt_of_le (h1 _ _ 5 (h 0 5 rfl) (h1 _ _ 4 (h 1 4 rfl) (h1 _ _ 3 (h 2 3 rfl) (h1 _ _ 2 (h 3 2 rfl) (h1 _ _ 1 (h 4 1 rfl) (by rw [Nat.one_mul]; exact h 5 0 rfl)))))) (hle 6 (by decide))
  | 6 => simp only [foldBlocksS, Nat.add_zero]; exact h1 _ _ 6 (h 0 6 rfl) (h1 _ _ 5 (h 1 5 rfl) (h1 _ _ 4 (h 2 4 rfl) (h1 _ _ 3 (h 3 3 rfl) (h1 _ _ 2 (h 4 2 rfl) (h1 _ _ 1 (h 5 1 rfl) (by rw [Nat.one_mul]; exact h 6 0 rfl))))))
  | _ + 7 => omega

def isSliceMatch (plan : Plan) (d_row : Bool) (i_row k_slice : Nat) (d_inc : Bool) (g : GridProfile) : Bool :=
  isRowMatch d_row i_row g && (g.inc == d_inc) && Nat.beq (part plan g) k_slice

theorem slice_lineAt_filter (plan : Plan) (w : Kind) (d_row : Bool) (i_row k_slice : Nat) (d_inc : Bool)
    (gs : List GridProfile) :
    ((gs.filter fun g => d_row == g.debt && Nat.beq i_row g.i).filter fun g => Nat.beq (part plan g) k_slice).filter
      (fun g => g.inc == d_inc) =
    gs.filter (isSliceMatch plan d_row i_row k_slice d_inc) := by
  simp only [List.filter_filter]
  congr 1; funext g
  unfold isSliceMatch isRowMatch
  cases (d_row == g.debt) <;> cases Nat.beq i_row g.i <;> cases Nat.beq (part plan g) k_slice <;> cases (g.inc == d_inc) <;> rfl

theorem mul3_rot (a b c : Nat) : a * b * c = b * c * a := by ac_rfl

theorem mergeF_len1_core (B a c p0 p1 p2 p3 p4 v1 v2 v3 vB vT : Nat) (b1 b2 b3 : Bool) :
    (if b1 = true then p0 * (a * v1 + c * v1 * B) else 0) +
    (if b2 = true then p1 * (a * v2 + c * v2 * B) else 0) +
    (if b3 = true then p2 * (a * v3 + c * v3 * B) else 0) +
    p3 * (a * vB + c * vB * B) + p4 * (a * vT + c * vT * B) =
    a * ((if b1 = true then p0 * v1 else 0) +
         (if b2 = true then p1 * v2 else 0) +
         (if b3 = true then p2 * v3 else 0) +
         p3 * vB + p4 * vT) +
    c * ((if b1 = true then p0 * v1 else 0) +
         (if b2 = true then p1 * v2 else 0) +
         (if b3 = true then p2 * v3 else 0) +
         p3 * vB + p4 * vT) * B := by
  cases b1 <;> cases b2 <;> cases b3 <;>
  · simp only [Bool.false_eq_true, if_true, if_false, Nat.zero_add, Nat.add_zero, Nat.mul_add, Nat.add_mul]
    ac_rfl

theorem mergeF_len1_alg (a c p0 p1 p2 p3 p4 v1 v2 v3 vB vT : Nat) (b1 b2 b3 : Bool) :
    (if b1 = true then p0 * packMAC a c v1 else 0) +
    (if b2 = true then p1 * packMAC a c v2 else 0) +
    (if b3 = true then p2 * packMAC a c v3 else 0) +
    p3 * packMAC a c vB + p4 * packMAC a c vT =
    a * ((if b1 = true then p0 * v1 else 0) +
         (if b2 = true then p1 * v2 else 0) +
         (if b3 = true then p2 * v3 else 0) +
         p3 * vB + p4 * vT) +
    c * ((if b1 = true then p0 * v1 else 0) +
         (if b2 = true then p1 * v2 else 0) +
         (if b3 = true then p2 * v3 else 0) +
         p3 * vB + p4 * vT) * 2 ^ 5760 := by
  rw [packMAC_eq a c v1, packMAC_eq a c v2, packMAC_eq a c v3, packMAC_eq a c vB, packMAC_eq a c vT]
  exact mergeF_len1_core (2 ^ 5760) a c p0 p1 p2 p3 p4 v1 v2 v3 vB vT b1 b2 b3

theorem mergeF_len2_core (B a c p0 p1 v0 v1 : Nat) :
    p0 * (a * v0 + c * v0 * B) + p1 * (a * v1 + c * v1 * B) =
      a * (p0 * v0 + p1 * v1) + c * (p0 * v0 + p1 * v1) * B := by
  simp only [Nat.mul_add, Nat.add_mul]; ac_rfl

theorem mergeF_len2_alg (a c p0 p1 v0 v1 : Nat) :
    p0 * packMAC a c v0 + p1 * packMAC a c v1 =
      a * (p0 * v0 + p1 * v1) + c * (p0 * v0 + p1 * v1) * 2 ^ 5760 := by
  rw [packMAC_eq a c v0, packMAC_eq a c v1]
  exact mergeF_len2_core (2 ^ 5760) a c p0 p1 v0 v1

theorem mergeT_len1_alg (a c p5 p6 vB vT : Nat) :
    p5 * packMAC a c vB + p6 * packMAC a c vT =
      a * (p5 * vB + p6 * vT) + c * (p5 * vB + p6 * vT) * 2 ^ 5760 :=
  mergeF_len2_alg a c p5 p6 vB vT

theorem mergeT_len2_core (B a c p2 vC : Nat) :
    p2 * (a * vC + c * vC * B) = a * (p2 * vC) + c * (p2 * vC) * B := by
  simp only [Nat.mul_add, Nat.add_mul]; ac_rfl

theorem mergeT_len2_alg (a c p2 vC : Nat) :
    p2 * packMAC a c vC = a * (p2 * vC) + c * (p2 * vC) * 2 ^ 5760 := by
  rw [packMAC_eq a c vC]
  exact mergeT_len2_core (2 ^ 5760) a c p2 vC

theorem addBlockLen1_match_nil (q : Stage) (bits : Nat) (rY : Tab Nat)
    (d_row : Bool) (i_row k_slice : Nat) (d_inc clear_t head_t : Bool) (n k : Nat) (t : MTree)
    (h : Nat.beq (sliceOfLen q.plan d_row i_row (Nat.add n k) 1) k_slice = true)
    (he : Bool.rec (motive := fun _ => BEntry)
            (Bool.rec (motive := fun _ => BEntry) (blockSplit q.w d_row i_row n k).e1F_NH (blockSplit q.w d_row i_row n k).e1F_H head_t)
            (Bool.rec (motive := fun _ => BEntry) (blockSplit q.w d_row i_row n k).e1T_NH (blockSplit q.w d_row i_row n k).e1T_H head_t) d_inc = .nil) :
    addBlockLen1 q bits rY d_row i_row k_slice d_inc clear_t head_t n k t = t := by
  unfold addBlockLen1; rw [h]; dsimp only; rw [he]

theorem addBlockLen1_match_cons_true (q : Stage) (bits : Nat) (rY : Tab Nat)
    (d_row : Bool) (i_row k_slice : Nat) (d_inc head_t : Bool) (n k : Nat) (t : MTree)
    (p0 l0 a0 c0 : Nat) (r0 : BEntry)
    (h : Nat.beq (sliceOfLen q.plan d_row i_row (Nat.add n k) 1) k_slice = true)
    (he : Bool.rec (motive := fun _ => BEntry)
            (Bool.rec (motive := fun _ => BEntry) (blockSplit q.w d_row i_row n k).e1F_NH (blockSplit q.w d_row i_row n k).e1F_H head_t)
            (Bool.rec (motive := fun _ => BEntry) (blockSplit q.w d_row i_row n k).e1T_NH (blockSplit q.w d_row i_row n k).e1T_H head_t) d_inc = .cons p0 l0 a0 c0 r0) :
    addBlockLen1 q bits rY d_row i_row k_slice d_inc true head_t n k t =
      addBlockLen1Aux true k 0 0 0 (rVecBothD bits rY d_inc n) (rVecTopD bits rY d_inc n) (.cons p0 l0 a0 c0 r0) t := by
  unfold addBlockLen1; rw [h]; dsimp only; rw [he]; dsimp only; rw [bindN_eq, bindN_eq]

theorem addBlockLen1_match_cons_false (q : Stage) (bits : Nat) (rY : Tab Nat)
    (d_row : Bool) (i_row k_slice : Nat) (d_inc head_t : Bool) (n k : Nat) (t : MTree)
    (p0 l0 a0 c0 : Nat) (r0 : BEntry)
    (h : Nat.beq (sliceOfLen q.plan d_row i_row (Nat.add n k) 1) k_slice = true)
    (he : Bool.rec (motive := fun _ => BEntry)
            (Bool.rec (motive := fun _ => BEntry) (blockSplit q.w d_row i_row n k).e1F_NH (blockSplit q.w d_row i_row n k).e1F_H head_t)
            (Bool.rec (motive := fun _ => BEntry) (blockSplit q.w d_row i_row n k).e1T_NH (blockSplit q.w d_row i_row n k).e1T_H head_t) d_inc = .cons p0 l0 a0 c0 r0) :
    addBlockLen1 q bits rY d_row i_row k_slice d_inc false head_t n k t =
      addBlockLen1Aux false k
        (Bool.rec 0 (rVecPinD bits rY d_inc n (Nat.add k 1)) (Nat.ble 4 (Nat.add k 1)))
        (Bool.rec 0 (rVecPinD bits rY d_inc n (Nat.add k 2)) (Nat.ble 4 (Nat.add k 2)))
        (Bool.rec 0 (rVecPinD bits rY d_inc n (Nat.add k 3)) (Nat.ble 4 (Nat.add k 3)))
        (rVecBothD bits rY d_inc n) (rVecTopD bits rY d_inc n) (.cons p0 l0 a0 c0 r0) t := by
  unfold addBlockLen1; rw [h]; dsimp only; rw [he]; dsimp only; rw [bindN_eq, bindN_eq, bindN_eq, bindN_eq, bindN_eq]

theorem addBlockLen2_match_nil (q : Stage) (bits : Nat) (rY : Tab Nat)
    (d_row : Bool) (i_row k_slice : Nat) (d_inc clear_t head_t : Bool) (n k : Nat) (t : MTree)
    (h : Bool.rec (Nat.beq (sliceOfLen q.plan d_row i_row (Nat.add n k) 3) k_slice) true
           (Nat.beq (sliceOfLen q.plan d_row i_row (Nat.add n k) 2) k_slice) = true)
    (he : Bool.rec (motive := fun _ => BEntry)
            (Bool.rec (motive := fun _ => BEntry) (blockSplit q.w d_row i_row n k).e2F_NH (blockSplit q.w d_row i_row n k).e2F_H head_t)
            (Bool.rec (motive := fun _ => BEntry) (blockSplit q.w d_row i_row n k).e2T_NH (blockSplit q.w d_row i_row n k).e2T_H head_t) d_inc = .nil) :
    addBlockLen2 q bits rY d_row i_row k_slice d_inc clear_t head_t n k t = t := by
  unfold addBlockLen2; dsimp only; rw [h]; dsimp only; rw [he]

theorem addBlockLen2_match_cons (q : Stage) (bits : Nat) (rY : Tab Nat)
    (d_row : Bool) (i_row k_slice : Nat) (d_inc clear_t head_t : Bool) (n k : Nat) (t : MTree)
    (p0 l0 a0 c0 : Nat) (r0 : BEntry)
    (h : Bool.rec (Nat.beq (sliceOfLen q.plan d_row i_row (Nat.add n k) 3) k_slice) true
           (Nat.beq (sliceOfLen q.plan d_row i_row (Nat.add n k) 2) k_slice) = true)
    (he : Bool.rec (motive := fun _ => BEntry)
            (Bool.rec (motive := fun _ => BEntry) (blockSplit q.w d_row i_row n k).e2F_NH (blockSplit q.w d_row i_row n k).e2F_H head_t)
            (Bool.rec (motive := fun _ => BEntry) (blockSplit q.w d_row i_row n k).e2T_NH (blockSplit q.w d_row i_row n k).e2T_H head_t) d_inc = .cons p0 l0 a0 c0 r0) :
    addBlockLen2 q bits rY d_row i_row k_slice d_inc clear_t head_t n k t =
      addBlockLen2Aux q.plan d_row i_row k_slice clear_t bits rY d_inc n k (Nat.add n k)
        (Bool.rec 0 (rVecCutD bits rY d_inc n) clear_t) (.cons p0 l0 a0 c0 r0) t := by
  unfold addBlockLen2; dsimp only; rw [h]; dsimp only; rw [he]; dsimp only; rw [bindN_eq]

theorem foldBlocksS_packs_eq (B s : Nat) (xs : Nat → Nat → List GridProfile) (f1 f2 : GridProfile → Nat) :
    foldBlocksS s (fun n k acc => ctotal (xs n k) (fun g => f1 g + f2 g * B) + acc) 0 =
    foldBlocksS s (fun n k acc => ctotal (xs n k) f1 + acc) 0 +
    foldBlocksS s (fun n k acc => ctotal (xs n k) f2 + acc) 0 * B := by
  rw [Nat.mul_comm _ B, ← foldBlocksS_mul, ← foldBlocksS_add]
  apply foldBlocksS_congr; intro n k _
  rw [← ctotal_mul_left, ← ctotal_add]
  apply ctotal_congr; intro g _; rw [Nat.mul_comm B]


end FastPoint
end
