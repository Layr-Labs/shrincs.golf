import ShrincsGolfCandidate.CamusA156.Base.Bounds
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.ChangeKernel
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.MomentBasis
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.RingEnvelope
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.RingPayment
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.GrowthRates
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.Falling
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.Offers
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.RootPop
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.CurveGrade
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.RingStrong
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.PanelBase
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.PanelG16
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.PanelG32
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.PanelG64
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.Late
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.TerminalWindow

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace ShrincsGolfCandidate.M_f1081aec281dd4d5
open ShrincsGolfCandidate.M_7bbd2524688565f9
open ShrincsGolfCandidate.M_8a6cd662e3d1aaf5
open ShrincsGolfCandidate.M_06c729b1d916a1af
open ShrincsGolfCandidate.M_8aa3fc03c80e7213
open ShrincsGolfCandidate.M_2a1f8d09c5435983
open ShrincsGolfCandidate.M_35c8e49272fde6d5
open ShrincsGolfCandidate.M_fbc3a77d81a3cdbe
open ShrincsGolfCandidate.M_fb8cd8213a763849
open ShrincsGolfCandidate.M_b380035546dec2a5
open ShrincsGolfCandidate.M_a291259801c79503
open ShrincsGolfCandidate.M_d5e4191c638e09e0
open ShrincsGolfCandidate.M_f036f3a7685add3e
open ShrincsGolfCandidate.M_8a4e1aa34c73ca93
open ShrincsGolfCandidate.M_624253bdba3d15b5

open ShrincsGolfCandidate.M_e6561a166a4c7055
open ShrincsGolfCandidate.M_ac7a6ce3c51b6faf
-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 21000
noncomputable section
namespace AggregatePrefix
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.Window A156.RowsClosed.WindowGeom A156.RowsClosed.BridgeStrip
open A156.RowsClosed.WindowSound4
open A156.RowsClosed.Calendar8.Fast.Pack
open AggregateRatesBook AggregateOffers AggregateMoment AggregateDemand

/-- The key of each step is a prefix length, independent of the final population. -/
noncomputable def run (p : Poly4) (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => roundStep4 p (run p x n)

theorem run_eq (top : Nat) (gs : Grades) (x n : Nat) :
    run (compileMix448 DEN22 top gs) x n = repRound DEN22 top gs x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change roundStep4 _ (run _ _ n) = roundStep _ _ _ (repRound _ _ _ _ n)
    rw [ih,roundStep4_eq]

noncomputable def chain (top : Nat) (cold hot : Grades) (n h : Nat) :=
  bindN (fmin n h) fun count =>
  bindN (Nat.sub n count) fun c =>
    run (compileMix448 DEN22 top hot)
      (run (compileMix448 DEN22 top cold) Q192 c) count

theorem chain_eq (top : Nat) (cold hot : Grades) (n h : Nat) :
    chain top cold hot n h =
      rounded DEN22 (top+1) (List.replicate (min n h) hot ++ List.replicate (n - min n h) cold) := by
  have base (c : Nat) :
      repRound DEN22 top cold Q192 c = rounded DEN22 (top+1) (List.replicate c cold) := by
    have a := repRound_eq_rounded DEN22 top cold [] c
    rw [List.append_nil] at a
    exact a
  delta chain
  rw [bindN_eq,bindN_eq,fmin_eq,run_eq,run_eq,base,repRound_eq_rounded]
  rfl

noncomputable def compute (top : Nat) (cold hot : Grades) (n h k : Nat) :=
  if Nat.ble k top then digit448 (chain top cold hot n h) k else 0

theorem compute_eq (top : Nat) (cold hot : Grades) (n h k : Nat)
    (hc : valid DEN22 0 cold) (hh : valid DEN22 0 hot) :
    compute top cold hot n h k =
      (rlookup DEN22 top (List.replicate (min n h) hot ++ List.replicate (n - min n h) cold)).getD k 0 := by
  have hv : (List.replicate (min n h) hot ++ List.replicate (n - min n h) cold).all (valid DEN22 0) := by
    rw [List.all_eq_true]
    intro g hg
    simp only [List.mem_append,List.mem_replicate] at hg
    rcases hg with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact hh
    exact hc
  delta compute rlookup direct
  simp only [beq_self_eq_true,Bool.or_true,hv,Bool.and_self,↓reduceIte,chain_eq,digit448_eq,Nat.ble_eq]

noncomputable def deep (n h : Nat) (s : Sector) (k : Nat) :=
  compute (8 * s.width) (deeperProfile s false) (deeperProfile s true) n h k

theorem deep_eq (n h : Nat) (s : Sector) (k : Nat) :
    deep n h s k = (fastDeeperTailsList n h s).getD k 0 :=
  compute_eq _ _ _ _ _ _ (deeper_valid_all s false) (deeper_valid_all s true)

noncomputable def aux (n h : Nat) (s : Sector) (k : Nat) :=
  match s with
  | .I | .L | .M | .P =>
    compute (16 * s.width) (extraProfile s false) (extraProfile s true) n h k
  | _ => (fastExtraTailsList n h s).getD k 0

theorem aux_eq (n h : Nat) (s : Sector) (k : Nat) :
    aux n h s k = (fastExtraTailsList n h s).getD k 0 := by
  have step (t : Sector) (ht : t ∈ [Sector.I, .L, .M, .P]) :
      compute (16 * t.width) (extraProfile t false) (extraProfile t true) n h k =
      (fastExtraTailsList n h t).getD k 0 :=
    compute_eq _ _ _ _ _ _ (extra_valid_all t ht false) (extra_valid_all t ht true)
  cases s with
  | R | N | S => rfl
  | I => exact step .I (by simp)
  | L => exact step .L (by simp)
  | M => exact step .M (by simp)
  | P => exact step .P (by simp)

end AggregatePrefix
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 21000
noncomputable section
namespace AggregatePrefix
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.Window A156.RowsClosed.WindowGeom A156.RowsClosed.BridgeStrip
open A156.RowsClosed.WindowSound4
open A156.RowsClosed.Calendar8.Fast.Pack
open AggregateRatesBook AggregateOffers AggregateMoment AggregateDemand

noncomputable def rawAt (deep aux : Nat → Nat → Sector → Nat → Nat) (dc : DeepContext) (e m h : Nat) (sec : Sector) (n : Nat)
    (center : Bool) (first used : Nat) : Nat :=
  let code := sec.code
  let k := dc.needForSec e sec
  let shift := if center then 8 * 128 - 6 else 0
  let z := deep (Nat.sub m n) (Nat.sub h used) code (Nat.sub k shift)
  match extraExceptions sec first with
  | none => z
  | some omitCnt =>
    if e > 26 ∨ dc.q > 35 ∨ omitCnt ≥ dc.q ∨ center then z
    else
      let goal := Nat.sub (dc.extraNeedForSec e sec) (Nat.mul 16 omitCnt)
      fmin z (aux (Nat.sub m n) (Nat.sub h used) code goal)


abbrev Charge := Nat → Nat → Nat → Sector → Nat → Bool → Nat → Nat → Nat

noncomputable def raw := rawAt deep aux

theorem raw_eq (q : Nat) (hq : q ≤ 79) :
    raw (buildDeepContext q) = (buildDeepContext q).extraRaw := by
  have hd : deep = (buildDeepContext q).deepTail := by
    funext n h s k
    rw [deep_eq,DeepContext.deepTail_eq hq]
  have ha : aux = (buildDeepContext q).extraTail := by
    funext n h s k
    rw [aux_eq,DeepContext.extraTail_eq hq]
  delta raw
  rw [hd,ha]
  rfl

noncomputable def paySome (R : Charge) (e m h tlen first : Nat) (ws : List Nat) (s : Sector) : Nat :=
  let v := (List.range ws.length).foldl (fun acc used =>
    bindN acc fun acc =>
    let k := ws.getD used 0
    match Nat.beq k 0 with
    | true => acc
    | false => Nat.add acc (Nat.mul k (R e m h s tlen false first used))) 0
  fdivCeil v (2040 ^ tlen)

noncomputable def payNone (R : Charge) (e m h tlen first : Nat) (ws : List Nat) : Nat :=
  let v := (List.range ws.length).foldl (fun acc used =>
    bindN acc fun acc =>
    let k := ws.getD used 0
    match Nat.beq k 0 with
    | true => acc
    | false =>
      let x := fmin (R e m h .N tlen true first used)
        (fdivCeil (Nat.mul (R e m h .P tlen false first used)
                           (R e m h .S tlen false first used)) Q192)
      Nat.add acc (Nat.mul k x)) 0
  fdivCeil v (2040 ^ tlen)

noncomputable def quad (q : Nat) (R : Charge) (e m h' : Nat) (pc : PinCache) : List Nat :=
  let pR := paySome R e m h' 1 6 pc.ws4 .R
  let pN := paySome R e m h' 0 6 [1] .N
  let pRN := Nat.add pR pN
  let u6 := paySome R e m h' 1 6 pc.ws4 .L
  let v6 := Nat.add (paySome R e m h' 2 6 pc.ws44 .I) (paySome R e m h' 2 6 pc.ws48 .I)
  let r6 := Nat.add (Nat.add pRN (paySome R e m h' 1 6 pc.ws8 .M)) (payNone R e m h' 1 6 pc.ws8)
  bindN pRN fun pRN => bindN r6 fun r6 => bindN u6 fun u6 => bindN v6 fun v6 =>
  let ru6 := Nat.add r6 u6
  let a := pc.pins4
  let inward := fmin (Nat.add (Nat.add (fdivCeil a 2) a) (R e m h' .I 0 false 6 0)) Q192
  bindN ru6 fun ru6 => bindN inward fun inward =>
  match Nat.ble q 35 with
  | false =>
    let alt0 := Nat.add (Nat.add (fdivCeil (Nat.mul r6 inward) Q192) u6) v6
    let alt1 := Nat.add (fdivCeil (Nat.add (Nat.mul r6 (Nat.add Q192 inward)) (Nat.mul Q192 u6)) (Nat.mul 2 Q192)) v6
    [ru6, v6, alt0, alt1]
  | true =>
    let r0 := Nat.add (Nat.add pRN (paySome R e m h' 1 0 pc.ws8 .M)) (payNone R e m h' 1 0 pc.ws8)
    let r1 := Nat.add (Nat.add pRN (paySome R e m h' 1 1 pc.ws8 .M)) (payNone R e m h' 1 1 pc.ws8)
    bindN r0 fun r0 => bindN r1 fun r1 =>
    let alt0 := Nat.add (Nat.add (fdivCeil (Nat.mul r0 inward) Q192) u6) v6
    let alt1 := Nat.add (fdivCeil (Nat.add (Nat.mul r1 (Nat.add Q192 inward)) (Nat.mul Q192 u6)) (Nat.mul 2 Q192)) v6
    [ru6, v6, alt0, alt1]


theorem quad_eq (dc : DeepContext) (e m h : Nat) (p : PinCache) :
    quad dc.q dc.extraRaw e m h p = dc.quad e m h p := rfl

noncomputable def values (D : Field) (e h m : Nat) :=
  if Nat.ble D.q 79 then
    bindN m fun m => bindN (fmin m h) fun h => bindN e fun e =>
      quad D.q (raw (buildDeepContext D.q)) e m h (mkPinCache m h)
  else D.values e h m

theorem values_eq : values = Field.values := by
  funext D e h m
  unfold values
  split
  · next hv =>
    rw [raw_eq _ (Nat.ble_eq.mp hv)]
    rfl
  rfl

end AggregatePrefix
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 21000
noncomputable section
namespace AggregatePrefix
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.Window A156.RowsClosed.WindowGeom A156.RowsClosed.BridgeStrip
open A156.RowsClosed.WindowSound4
open A156.RowsClosed.Calendar8.Fast.Pack
open AggregateRatesBook AggregateOffers AggregateMoment AggregateDemand


abbrev Prices := Field → Nat → Nat → Nat → List Nat

noncomputable def getComp (V : Prices) (D : Field) (e h m : Nat) : Nat × Nat × Nat × Nat × Nat :=
  if e ≥ 28 then D.broad.getComp e h m else
    let h' := fmin m h
    let xs := V D e h m
    let a := fdivCeil (Nat.mul (Nat.add m (Nat.mul 3 h')) Q192) 2040
    let p44 := deeperPins m h' [4,4]
    let rem := fmin (xs.getD 0 0) (D.broad.getWide e m false)
    (a, fdivCeil p44 2, Nat.add p44 (deeperPins m h' [4,8]), rem, Nat.add rem (xs.getD 1 0))

noncomputable def getAlt (V : Prices) (D : Field) (e h m mode : Nat) :=
  if e < 28 then
    let xs := V D e h m
    if mode = 0 then xs.getD 2 0 else if mode = 1 then xs.getD 3 0
    else Nat.add (xs.getD 0 0) (xs.getD 1 0)
  else fastDeeperNoncentral e D.q h m mode

noncomputable def singletonBill (V : Prices) (pb : Field) (e h m mode r : Nat) (fine : Bool) :
    SingletonBill :=
  let v := (getComp V pb) e h m
  let c := pinPrices e m (fmin m h)
  let all := pb.broad.wideSplit e m mode
  let x := v.2.2.2.2
  let choose := fine && decide (e ≤ 27)
  let alt := if choose then (getAlt V pb) e h m mode else 0
  let keep := choose && decide (h < m ∧ r ≤ 1 ∧ alt ≤ fmin x all * 2)
  let deep := if keep then alt else fmin (if choose then fmin x alt else x) all
  let rem := if fine then deep else fmin v.2.2.2.1 all
  ⟨immOne mode v.1, immTwo mode v.2.1 + cTwo fine mode v.2.2.1 c,
    cThree fine mode c, rem, deep, keep⟩

noncomputable def singleFees (V : Prices) (pb : Field) (e h m mode r : Nat) (fine : Bool) :
    List Line :=
  let b := (singletonBill V pb) e h m mode r fine
  if decide (pb.broad.wideSplit e m mode ≤ b.total ∧ h = m ∧ e ≤ 27 ∧ 17 ≤ pb.q) then
    [⟨-1, 2, 0, pb.broad.wideSplit e m mode, pb.broad.wideSplit e m mode⟩]
  else b.lines

noncomputable def perWindow (V : Prices) (pb : Field) (e m h mode : Nat) : Charges :=
  let v := (getComp V pb) e h m
  ⟨jointImmediate mode v.1 v.2.1, v.2.2.1, v.2.2.2.1, pb.broad.reverseWide e m mode⟩

noncomputable def feesClean (V : Prices) (pb : Field) (j : Nat) (hits : List Hit)
    (h : Nat) (head : Bool) (m : Nat) : List Line :=
  match hits with
  | [] => [⟨0, 0, 0, Q192, 0⟩]
  | [hit] =>
    let e := hit.date j
    (singleFees V pb) e (fmin h m) m hit.mode hit.offset (refinePair e hit.free head)
  | x :: y :: zs =>
    manyFees ((x :: y :: zs).map fun t => (perWindow V pb) (t.date j) m (fmin h m) t.mode)


noncomputable def charges (V : Prices) (f : Field) (j : Nat) : BillAt := fun p d a head =>
  bindN (fmax 2 (Nat.sub f.q d)) fun m =>
  bindN (hFromSlot m a) fun h =>
    feesClean V f j (hitTab.get p) h head m

theorem charges_eq (f : Field) (j : Nat) :
    charges values f j = AggregateDemand.charges f j := by
  rw [values_eq]
  funext p d a head
  delta charges AggregateDemand.charges
  simp only [bindN_eq]
  match hitTab.get p with
  | [] | [_] | _::_::_ => rfl

noncomputable def region (D : Geometry) (b : AggregateMoment.Band) (j : Nat) (f : Book) (d : Nat) (qs : List Nat) :=
  qs.all fun k =>
    bindN (max 5 k) fun q =>
    bindN (Nat.sub q b.shift) fun x =>
      AggregateGeometry.byLoss x j d f (charges values (D q) j)

theorem original {D : Geometry} {b : AggregateMoment.Band} {j : Nat} {f : Book} {d : Nat} {qs : List Nat}
    (h : region D b j f d qs) : AggregateDemand.region D b j f d qs := by
  delta AggregateDemand.region
  simpa only [region,charges_eq] using h

end AggregatePrefix
end

end ShrincsGolfCandidate.M_f1081aec281dd4d5

namespace ShrincsGolfCandidate.M_f1081aec281dd4d5
section
set_option maxHeartbeats 0
set_option Elab.async false
set_option autoImplicit false
noncomputable section
open ShrincsGolfCandidate.M_ac7a6ce3c51b6faf
open ShrincsGolfCandidate.M_a291259801c79503.AggregateRing.Strong
open AggregateGeometry
open A156.RowsClosed.Calendar8.Grid A156.RowsClosed.Window A156.RowsClosed.WindowGeom

/-! ## Shared Helpers -/

private theorem divCeil_le_iff' {a b c : Nat} (hb : 0 < b) :
    divCeil a b ≤ c ↔ a ≤ c * b := by
  unfold divCeil
  have h1 : (a + b - 1) / b ≤ c ↔ a + b - 1 < (c + 1) * b := by
    constructor
    · intro h
      have := Nat.div_lt_iff_lt_mul hb |>.mp (Nat.lt_succ_of_le h)
      exact this
    · intro h
      have := Nat.div_lt_iff_lt_mul hb |>.mpr h
      omega
  rw [h1, Nat.succ_mul]
  omega

private theorem le_divCeil_iff' {a b c : Nat} (hb : 0 < b) (hc : 0 < c) :
    c ≤ divCeil a b ↔ (c - 1) * b < a := by
  have h := divCeil_le_iff' (a := a) (b := b) (c := c - 1) hb
  omega

private theorem foldl_max_init (f : Nat → Nat) :
    ∀ (ls : List Nat) (z : Nat),
      ls.foldl (fun w i => max w (f i)) z = max z (ls.foldl (fun w i => max w (f i)) 0) := by
  intro ls; induction ls with
  | nil => intro z; simp
  | cons a rest ih =>
    intro z
    simp only [List.foldl_cons, Nat.zero_max]
    rw [ih (max z (f a)), ih (f a), Nat.max_assoc]

private theorem foldl_max_le_iff' (f : Nat → Nat) (M : Nat) :
    ∀ (ls : List Nat),
      ls.foldl (fun w i => max w (f i)) 0 ≤ M ↔ ∀ i ∈ ls, f i ≤ M := by
  intro ls; induction ls with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, Nat.zero_max, List.mem_cons, forall_eq_or_imp]
    rw [foldl_max_init, Nat.max_le, ih]

private theorem foldl_max_gt_iff' (f : Nat → Nat) (L : Nat) :
    ∀ (ls : List Nat),
      L < ls.foldl (fun w i => max w (f i)) 0 ↔ ∃ i ∈ ls, L < f i := by
  intro ls
  have h := foldl_max_le_iff' f L ls
  constructor
  · intro hlt
    by_contra hno
    have hall : ∀ i ∈ ls, f i ≤ L := by
      intro i hi
      by_contra hgt
      exact hno ⟨i, hi, by omega⟩
    have := h.mpr hall
    omega
  · rintro ⟨i, hi, hgt⟩
    by_contra hle
    have := h.mp (by omega) i hi
    omega

private theorem foldl_max_stop (f : Nat → Nat) (stop : Nat) :
    ∀ (ls : List Nat) (z : Nat),
      let r := ls.foldl (fun w i => if stop ≤ w then w else max w (f i)) z
      let full := ls.foldl (fun w i => max w (f i)) z
      (r < stop → r = full) ∧ r ≤ full := by
  intro ls; induction ls with
  | nil => intro z; exact ⟨fun _ => rfl, Nat.le_refl _⟩
  | cons a rest ih =>
    intro z
    simp only [List.foldl_cons]
    by_cases hsz : stop ≤ z
    · rw [if_pos hsz]
      have hconst : ∀ (xs : List Nat) (w : Nat), stop ≤ w →
          xs.foldl (fun w i => if stop ≤ w then w else max w (f i)) w = w := by
        intro xs; induction xs with
        | nil => intro _ _; rfl
        | cons b bs ihb => intro w hw; simp only [List.foldl_cons, hw, ↓reduceIte]; exact ihb w hw
      rw [hconst rest z hsz]
      have hle : z ≤ rest.foldl (fun w i => max w (f i)) (max z (f a)) := by
        rw [foldl_max_init]; omega
      exact ⟨fun hlt => absurd hsz (by omega), hle⟩
    · rw [if_neg hsz]
      exact ih (max z (f a))

/-! ## Part 1: FastGridFarV2 -/

namespace FastGridFarV2
open A156.RowsClosed.Calendar8.Grid A156.RowsClosed.Window
open AggregateGeometry.Far (Pairing expected)

def smaller (x y : Nat) := Nat.sub x (Nat.sub x y)

theorem smaller_eq (x y : Nat) : smaller x y = fmin x y := by
  rw [fmin_eq]; change x - (x - y) = min x y; omega

/-- Normalized single-width pair lookup (avoids tuple alloc + enables WHNF caching on `ka, kb`). -/
def pairU (fc : FarContext) (needW : Tab Nat) (u i j : Nat) : Nat :=
  bindN (needW.get (Nat.sub fc.q j)) fun ka =>
  bindN (needW.get (Nat.sub fc.q i)) fun kb =>
  match u with
  | 0 => Nat.mul (readFarChunk fc.L fc.laneMask 512 6 fc.far64_0 i ka)
                 (readFarChunk fc.L fc.laneMask 512 6 fc.far64_1 j kb)
  | 1 => Nat.mul (readFarChunk fc.L fc.laneMask 768 6 fc.far96_0 i ka)
                 (readFarChunk fc.L fc.laneMask 768 6 fc.far96_1 j kb)
  | 2 => Nat.mul (readFarChunk fc.L fc.laneMask 896 6 fc.far112_0 i ka)
                 (readFarChunk fc.L fc.laneMask 896 6 fc.far112_1 j kb)
  | _ => Nat.mul (readFarChunk fc.L fc.laneMask 960 6 fc.far120_0 i ka)
                 (readFarChunk fc.L fc.laneMask 960 6 fc.far120_1 j kb)

theorem pairU_eq (fc : FarContext) (needH : Tab (Tab Nat)) (u i j : Nat) :
    pairU fc (needH.get u) u i j = fc.pair needH i j u := by
  unfold pairU FarContext.pair
  simp only [bindN_eq]
  cases u with
  | zero => rfl
  | succ u => cases u with
    | zero => rfl
    | succ u => cases u with
      | zero => rfl
      | succ u => rfl

/-- Fixed `farInner`: checks `best' ≤ worst` AND `best' ≤ paid` BEFORE computing `r1, r2`,
    and hoists `needW := needH.get u` once per `u`. -/
def inner2 (fc : FarContext) (needH : Tab (Tab Nat)) (i j worst : Nat) :
    Nat → Nat → Nat → Nat
  | 0, _, best => best
  | rem + 1, paid, best =>
    match Nat.ble best paid with
    | true => best
    | false =>
      match Nat.ble best worst with
      | true => best
      | false =>
        let u := Nat.sub 3 rem
        let needW := needH.get u
        let fp := pairU fc needW u i j
        let best' := smaller best (Nat.add paid fp)
        bindN best' fun best' =>
        match Nat.ble best' worst with
        | true => best'
        | false =>
          match Nat.blt u 3 && Nat.blt paid best' with
          | true =>
            let r1 := match Nat.blt 0 i with
              | true => bindN (Nat.sub i 1) fun i1 => Nat.mul i (pairU fc needW u i1 j)
              | false => 0
            let r2 := match Nat.blt 0 j with
              | true => bindN (Nat.sub j 1) fun j1 => Nat.mul j (pairU fc needW u i j1)
              | false => 0
            let paid' := Nat.add paid (Nat.mul (Nat.shiftLeft 4 u) (Nat.add r1 r2))
            bindN paid' fun paid' =>
            inner2 fc needH i j worst rem paid' best'
          | false =>
            inner2 fc needH i j worst rem paid best'

theorem farInner_le_worst (fc : FarContext) (needH : Tab (Tab Nat)) (i j worst rem paid best : Nat)
    (h : Nat.ble best worst = true) :
    fc.farInner needH i j worst rem paid best = best := by
  cases rem with
  | zero => rfl
  | succ rem =>
    unfold FarContext.farInner
    cases Nat.ble best paid <;> simp [h]

theorem inner2_eq (fc : FarContext) (needH : Tab (Tab Nat)) (i j worst rem paid best : Nat) :
    inner2 fc needH i j worst rem paid best = fc.farInner needH i j worst rem paid best := by
  induction rem generalizing paid best with
  | zero => rfl
  | succ rem ih =>
    rw [inner2, FarContext.farInner]
    cases Nat.ble best paid with
    | true => rfl
    | false =>
      dsimp only
      cases Nat.ble best worst with
      | true => rfl
      | false =>
        dsimp only
        rw [pairU_eq, smaller_eq, bindN_eq]
        set u := Nat.sub 3 rem
        set best' := fmin best (Nat.add paid (fc.pair needH i j u))
        cases hbw : Nat.ble best' worst with
        | true =>
          dsimp only
          rw [bindN_eq, bindN_eq, farInner_le_worst _ _ _ _ _ _ _ _ hbw]
        | false =>
          dsimp only
          cases hcond : Nat.blt u 3 && Nat.blt paid best' with
          | false =>
            dsimp only
            rw [bindN_eq, bindN_eq, ih]
          | true =>
            dsimp only
            simp only [bindN_eq, pairU_eq]
            rw [ih]
            rfl

theorem farInner_le_best (fc : FarContext) (needH : Tab (Tab Nat)) (i j worst : Nat) :
    ∀ rem paid best, fc.farInner needH i j worst rem paid best ≤ best := by
  intro rem; induction rem with
  | zero => intro _ best; exact Nat.le_refl _
  | succ rem ih =>
    intro paid best
    unfold FarContext.farInner
    cases Nat.ble best paid <;> dsimp only
    · cases Nat.ble best worst <;> dsimp only
      · rw [bindN_eq, bindN_eq]
        refine Nat.le_trans (ih _ _) ?_
        rw [fmin_eq]; exact Nat.min_le_left _ _
      · exact Nat.le_refl _
    · exact Nat.le_refl _

theorem max_farInner_eq (fc : FarContext) (needH : Tab (Tab Nat)) (i j worst : Nat) :
    ∀ rem paid best,
      max worst (fc.farInner needH i j worst rem paid best) =
      max worst (fc.farInner needH i j 0 rem paid best) := by
  intro rem; induction rem with
  | zero => intro _ _; rfl
  | succ rem ih =>
    intro paid best
    have hle2 : fc.farInner needH i j 0 (rem + 1) paid best ≤ best := farInner_le_best _ _ _ _ _ _ _ _
    conv => lhs; unfold FarContext.farInner
    cases hbp : Nat.ble best paid <;> dsimp only
    · cases hbw : Nat.ble best worst <;> dsimp only
      · have h0 : Nat.ble best 0 = false := by
          have : ¬ best ≤ worst := by intro h0; have := Nat.ble_eq.mpr h0; rw [hbw] at this; cases this
          apply Bool.eq_false_iff.mpr; intro h1; have := Nat.ble_eq.mp h1; omega
        conv => rhs; unfold FarContext.farInner
        rw [hbp, h0]; dsimp only
        rw [bindN_eq, bindN_eq, bindN_eq, bindN_eq]
        exact ih _ _
      · have hle : best ≤ worst := Nat.ble_eq.mp hbw
        omega
    · conv => rhs; unfold FarContext.farInner
      rw [hbp]

private def evalFar (fc : FarContext) (needH : Tab (Tab Nat)) (m den one i : Nat) : Nat :=
  let j := Nat.sub m i
  let init := Nat.sub den (Nat.mul (fc.pow1019.get i) (fc.pow1018.get j))
  fc.farInner needH i j 0 4 init one

private theorem evalFar_le_one (fc : FarContext) (needH : Tab (Tab Nat)) (m den one i : Nat) :
    evalFar fc needH m den one i ≤ one :=
  farInner_le_best _ _ _ _ _ _ _ _

private theorem farMinFast_eq_full (fc : FarContext) (e m cap : Nat)
    (hcap : cap ≠ 0) (hden : 0 < fc.pow1020.get m) :
    let h := Nat.sub 28 e
    let den := fc.pow1020.get m
    let one := readFarChunk fc.L fc.laneMask 2048 8 fc.far256 m (fc.need256.get h)
    let needH := fc.needFar.get h
    let B := (peakOrder m).foldl (fun w i => max w (evalFar fc needH m den one i)) 0
    fc.farMinFast e m cap = min cap (divCeil (Q192 * B) den) := by
  unfold FarContext.farMinFast
  have hbeq : Nat.beq cap 0 = false := by
    apply Bool.eq_false_iff.mpr; intro h; exact hcap (Nat.eq_of_beq_eq_true h)
  rw [hbeq]; dsimp only
  simp only [bindN_eq, fmin_eq, fdivCeil_eq]
  set h := Nat.sub 28 e
  set den := fc.pow1020.get m
  set one := readFarChunk fc.L fc.laneMask 2048 8 fc.far256 m (fc.need256.get h)
  set capW := divCeil (cap * den) Q192
  set stop := min one capW
  set needH := fc.needFar.get h
  have hstep : ∀ (w i : Nat),
      (match Nat.ble stop w with
        | true => w
        | false =>
          fmax w (fc.farInner needH i (Nat.sub m i) w 4 (Nat.sub den (Nat.mul (fc.pow1019.get i) (fc.pow1018.get (Nat.sub m i)))) one)) =
      (if stop ≤ w then w else max w (evalFar fc needH m den one i)) := by
    intro w i
    cases hs : Nat.ble stop w <;> dsimp only
    · have hn : ¬ stop ≤ w := by intro h0; have := Nat.ble_eq.mpr h0; rw [hs] at this; cases this
      rw [if_neg hn, fmax_eq]
      exact max_farInner_eq fc needH i (Nat.sub m i) w 4 _ one
    · rw [if_pos (Nat.ble_eq.mp hs)]
  have hfold_eq : (peakOrder m).foldl (fun w i =>
      match Nat.ble stop w with
      | true => w
      | false =>
        fmax w (fc.farInner needH i (Nat.sub m i) w 4 (Nat.sub den (Nat.mul (fc.pow1019.get i) (fc.pow1018.get (Nat.sub m i)))) one)) 0 =
    (peakOrder m).foldl (fun w i => if stop ≤ w then w else max w (evalFar fc needH m den one i)) 0 := by
    congr 1; funext w i; exact hstep w i
  change min cap (divCeil (Q192 * (peakOrder m).foldl (fun w i =>
      match Nat.ble stop w with
      | true => w
      | false =>
        fmax w (fc.farInner needH i (Nat.sub m i) w 4 (Nat.sub den (Nat.mul (fc.pow1019.get i) (fc.pow1018.get (Nat.sub m i)))) one)) 0) den) = _
  rw [hfold_eq]
  have ⟨h1, h2⟩ := foldl_max_stop (evalFar fc needH m den one) stop (peakOrder m) 0
  set r := (peakOrder m).foldl (fun w i => if stop ≤ w then w else max w (evalFar fc needH m den one i)) 0
  set B := (peakOrder m).foldl (fun w i => max w (evalFar fc needH m den one i)) 0
  have hB_le_one : B ≤ one := (foldl_max_le_iff' _ one _).mpr (fun i _ => evalFar_le_one _ _ _ _ _ _)
  by_cases hlt : r < stop
  · rw [h1 hlt]
  · have hstop_le : stop ≤ r := by omega
    by_cases ho : one ≤ capW
    · have hst : stop = one := Nat.min_eq_left ho
      have : r = B := by omega
      rw [this]
    · have hst : stop = capW := Nat.min_eq_right (by omega)
      have hQ : 0 < Q192 := by decide
      have hcapW_le : capW ≤ r := by omega
      have hmul_r : cap * den ≤ Q192 * r := by
        have hc := (divCeil_le_iff' hQ).mp (Nat.le_refl capW)
        have hle := Nat.mul_le_mul_right Q192 hcapW_le
        rw [Nat.mul_comm r Q192] at hle
        exact Nat.le_trans hc hle
      have hmul_B : cap * den ≤ Q192 * B := Nat.le_trans hmul_r (Nat.mul_le_mul_left Q192 h2)
      have hr_ge : cap ≤ divCeil (Q192 * r) den := by
        have := (divCeil_le_iff' hden).mpr (Nat.le_refl (cap * den))
        have h1' : cap ≤ divCeil (cap * den) den := by
          rw [le_divCeil_iff' hden (by omega)]
          have : (cap - 1) * den + den = cap * den := by
            cases cap with | zero => contradiction | succ k => simp [Nat.succ_mul]
          omega
        exact Nat.le_trans h1' (divCeil_mono hmul_r)
      have hB_ge : cap ≤ divCeil (Q192 * B) den :=
        Nat.le_trans hr_ge (divCeil_mono (Nat.mul_le_mul_left Q192 h2))
      rw [Nat.min_eq_left hr_ge, Nat.min_eq_left hB_ge]

def goFar (fc : FarContext) (needH : Tab (Tab Nat)) (m den one loW hiW : Nat) :
    Bool → List Nat → Bool
  | found, [] => found
  | true, i :: rest =>
    bindN i fun i =>
    bindN (Nat.sub m i) fun j =>
    bindN (Nat.sub den (Nat.mul (fc.pow1019.get i) (fc.pow1018.get j))) fun init =>
    match Nat.ble (inner2 fc needH i j hiW 4 init one) hiW with
    | true => goFar fc needH m den one loW hiW true rest
    | false => false
  | false, i :: rest =>
    bindN i fun i =>
    bindN (Nat.sub m i) fun j =>
    bindN (Nat.sub den (Nat.mul (fc.pow1019.get i) (fc.pow1018.get j))) fun init =>
    bindN (inner2 fc needH i j loW 4 init one) fun v =>
    match Nat.ble v loW with
    | true => goFar fc needH m den one loW hiW false rest
    | false =>
      match Nat.ble v hiW with
      | true => goFar fc needH m den one loW hiW true rest
      | false => false

private theorem goFar_sound (fc : FarContext) (needH : Tab (Tab Nat)) (m den one loW hiW : Nat)
    (hlh : loW ≤ hiW) :
    ∀ (found : Bool) (ls : List Nat),
      goFar fc needH m den one loW hiW found ls = true →
      (∀ i ∈ ls, evalFar fc needH m den one i ≤ hiW) ∧
      (found = false → ∃ i ∈ ls, loW < evalFar fc needH m den one i) := by
  intro found ls
  induction ls generalizing found with
  | nil =>
    intro h
    cases found
    · cases h
    · exact ⟨fun _ hx => (by cases hx), fun hf => (by cases hf)⟩
  | cons i rest ih =>
    intro h
    cases found
    · unfold goFar at h
      simp only [bindN_eq, inner2_eq] at h
      set j := Nat.sub m i
      set init := Nat.sub den (Nat.mul (fc.pow1019.get i) (fc.pow1018.get j))
      set v := fc.farInner needH i j loW 4 init one
      have hmax : max loW v = max loW (evalFar fc needH m den one i) :=
        max_farInner_eq fc needH i j loW 4 init one
      cases hvl : Nat.ble v loW <;> simp only [hvl] at h
      · cases hvh : Nat.ble v hiW <;> simp only [hvh] at h
        · cases h
        · have hv_gt : loW < v := by
            have : ¬ v ≤ loW := by intro h0; have := Nat.ble_eq.mpr h0; rw [hvl] at this; cases this
            omega
          have hv_le : v ≤ hiW := Nat.ble_eq.mp hvh
          have heval_eq : evalFar fc needH m den one i = v := by omega
          have ⟨hall, _⟩ := ih true h
          refine ⟨fun x hx => ?_, fun _ => ⟨i, by simp, by omega⟩⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · exact hall x hx'
      · have hv_le : v ≤ loW := Nat.ble_eq.mp hvl
        have heval_le : evalFar fc needH m den one i ≤ loW := by omega
        have ⟨hall, hex⟩ := ih false h
        refine ⟨fun x hx => ?_, fun _ => ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · exact hall x hx'
        · obtain ⟨w, hw, hgt⟩ := hex rfl
          exact ⟨w, List.mem_cons_of_mem _ hw, hgt⟩
    · unfold goFar at h
      simp only [bindN_eq, inner2_eq] at h
      set j := Nat.sub m i
      set init := Nat.sub den (Nat.mul (fc.pow1019.get i) (fc.pow1018.get j))
      set v := fc.farInner needH i j hiW 4 init one
      have hmax : max hiW v = max hiW (evalFar fc needH m den one i) :=
        max_farInner_eq fc needH i j hiW 4 init one
      cases hvh : Nat.ble v hiW <;> simp only [hvh] at h
      · cases h
      · have hv_le : v ≤ hiW := Nat.ble_eq.mp hvh
        have heval_le : evalFar fc needH m den one i ≤ hiW := by omega
        have ⟨hall, _⟩ := ih true h
        refine ⟨fun x hx => ?_, fun hf => by cases hf⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact heval_le
        · exact hall x hx'

def checkBest (fc : FarContext) (e m cap exp : Nat) : Bool :=
  match Nat.beq cap 0 with
  | true => Nat.beq exp 0
  | false =>
    match Nat.ble exp cap with
    | false => false
    | true =>
      let h := Nat.sub 28 e
      let den := fc.pow1020.get m
      bindN den fun den =>
      match Nat.blt 0 den with
      | false => false
      | true =>
        let one := readFarChunk fc.L fc.laneMask 2048 8 fc.far256 m (fc.need256.get h)
        bindN one fun one =>
        let hiW := Nat.div (Nat.mul exp den) Q192
        let loW := match Nat.beq exp 0 with
          | true => 0
          | false => Nat.div (Nat.mul (Nat.sub exp 1) den) Q192
        bindN hiW fun hiW => bindN loW fun loW =>
        let needH := fc.needFar.get h
        match Nat.blt exp cap && Nat.blt hiW one with
        | false =>
          match Nat.beq exp 0 with
          | true => true
          | false =>
            (peakOrder m).any fun i =>
              bindN i fun i =>
              bindN (Nat.sub m i) fun j =>
              bindN (Nat.sub den (Nat.mul (fc.pow1019.get i) (fc.pow1018.get j))) fun init =>
              Nat.blt loW (inner2 fc needH i j loW 4 init one)
        | true =>
          goFar fc needH m den one loW hiW (Nat.beq exp 0) (peakOrder m)

theorem checkBest_sound (fc : FarContext) (e m cap exp : Nat)
    (h : checkBest fc e m cap exp = true) : fc.farMinFast e m cap = exp := by
  have hQ : 0 < Q192 := by decide
  unfold checkBest at h
  cases hc0 : Nat.beq cap 0 <;> simp only [hc0] at h
  · have hcap_ne : cap ≠ 0 := fun hc => by rw [hc] at hc0; cases hc0
    cases hec : Nat.ble exp cap <;> simp only [hec] at h
    · cases h
    · have hexp_le : exp ≤ cap := Nat.ble_eq.mp hec
      rw [bindN_eq] at h
      set den := fc.pow1020.get m
      cases hd0 : Nat.blt 0 den <;> simp only [hd0] at h
      · cases h
      · have hden : 0 < den := Nat.blt_eq.mp hd0
        rw [farMinFast_eq_full fc e m cap hcap_ne hden]
        simp only [bindN_eq] at h ⊢
        set h28 := Nat.sub 28 e
        set one := readFarChunk fc.L fc.laneMask 2048 8 fc.far256 m (fc.need256.get h28)
        set hiW := (exp * den) / Q192
        set loW := match Nat.beq exp 0 with | true => 0 | false => ((exp - 1) * den) / Q192
        set needH := fc.needFar.get h28
        set B := (peakOrder m).foldl (fun w i => max w (evalFar fc needH m den one i)) 0
        change min cap (divCeil (Q192 * B) den) = exp
        have hB_le_one : B ≤ one := (foldl_max_le_iff' _ one _).mpr (fun i _ => evalFar_le_one _ _ _ _ _ _)
        have hlo_div : ∀ (hne : exp ≠ 0), loW < B → exp ≤ divCeil (Q192 * B) den := by
          intro hne hlt
          have hbe : Nat.beq exp 0 = false := by
            apply Bool.eq_false_iff.mpr; intro h0; exact hne (Nat.eq_of_beq_eq_true h0)
          have hlt' : ((exp - 1) * den) / Q192 < B := by simpa only [loW, hbe] using hlt
          have hmul : (exp - 1) * den < Q192 * B := by
            have := Nat.lt_of_not_le (fun hle => Nat.not_lt_of_ge ((Nat.le_div_iff_mul_le hQ).mpr (by rw [Nat.mul_comm]; exact hle)) hlt')
            exact this
          exact (le_divCeil_iff' hden (by omega)).mpr hmul
        have hhi_div : B ≤ hiW → divCeil (Q192 * B) den ≤ exp := by
          intro hle
          have hmul : Q192 * B ≤ exp * den := by
            rw [Nat.mul_comm]
            exact (Nat.le_div_iff_mul_le hQ).mp hle
          exact (divCeil_le_iff' hden).mpr hmul
        change (match Nat.blt exp cap && Nat.blt hiW one with
          | false => match Nat.beq exp 0 with | true => true | false => (peakOrder m).any _
          | true => goFar fc needH m den one loW hiW (Nat.beq exp 0) (peakOrder m)) = true at h
        cases hnh : Nat.blt exp cap && Nat.blt hiW one <;> simp only [hnh] at h
        · -- needHi = false: either exp = cap OR one ≤ hiW
          cases he0 : Nat.beq exp 0 <;> simp only [he0] at h
          · have hne : exp ≠ 0 := fun h0 => by rw [h0] at he0; cases he0
            rw [List.any_eq_true] at h
            obtain ⟨i, hi, hlt⟩ := h
            simp only [inner2_eq] at hlt
            have hlo_eq : loW = Nat.div (Nat.mul (Nat.sub exp 1) den) Q192 := by simp [loW, he0]; rfl
            have hlt' : loW < fc.farInner needH i (Nat.sub m i) loW 4 (Nat.sub den (Nat.mul (fc.pow1019.get i) (fc.pow1018.get (Nat.sub m i)))) one := by
              rw [hlo_eq]; exact Nat.blt_eq.mp hlt
            have hmax := max_farInner_eq fc needH i (Nat.sub m i) loW 4 (Nat.sub den (Nat.mul (fc.pow1019.get i) (fc.pow1018.get (Nat.sub m i)))) one
            have heval_gt : loW < evalFar fc needH m den one i := by
              change loW < fc.farInner needH i (Nat.sub m i) 0 4 (Nat.sub den (Nat.mul (fc.pow1019.get i) (fc.pow1018.get (Nat.sub m i)))) one
              omega
            have hB_gt : loW < B := (foldl_max_gt_iff' _ loW _).mpr ⟨i, hi, heval_gt⟩
            have hge := hlo_div hne hB_gt
            by_cases hlt_cap : exp < cap
            · have hnot_hi : ¬ hiW < one := by
                intro hlt_ho
                rw [Nat.blt_eq.mpr hlt_cap, Nat.blt_eq.mpr hlt_ho] at hnh; cases hnh
              have hle := hhi_div (Nat.le_trans hB_le_one (by omega))
              omega
            · have : exp = cap := by omega
              omega
          · have hexp0 : exp = 0 := Nat.eq_of_beq_eq_true he0
            subst hexp0
            have hlt_cap : 0 < cap := by omega
            have hnot_hi : ¬ hiW < one := by
              intro hlt_ho
              rw [Nat.blt_eq.mpr hlt_cap, Nat.blt_eq.mpr hlt_ho] at hnh; cases hnh
            have hhi0 : hiW = 0 := by change (0 * den) / Q192 = 0; simp
            have hB0 : B = 0 := by omega
            rw [hB0, Nat.mul_zero, divCeil, Nat.zero_add, Nat.div_eq_of_lt (by omega)]; simp
        · -- needHi = true: goFar ran
          have hlh : loW ≤ hiW := by
            cases he0 : Nat.beq exp 0 <;> simp only [loW, hiW, he0]
            · exact Nat.div_le_div_right (Nat.mul_le_mul_right den (Nat.sub_le exp 1))
            · exact Nat.zero_le _
          have ⟨hall, hex⟩ := goFar_sound fc needH m den one loW hiW hlh (Nat.beq exp 0) (peakOrder m) h
          have hB_le : B ≤ hiW := (foldl_max_le_iff' _ hiW _).mpr hall
          have hle := hhi_div hB_le
          cases he0 : Nat.beq exp 0
          · have hne : exp ≠ 0 := fun h0 => by rw [h0] at he0; cases he0
            obtain ⟨i, hi, hgt⟩ := hex he0
            have hB_gt : loW < B := (foldl_max_gt_iff' _ loW _).mpr ⟨i, hi, hgt⟩
            have hge := hlo_div hne hB_gt
            omega
          · have hexp0 : exp = 0 := Nat.eq_of_beq_eq_true he0
            subst hexp0
            have hhi0 : hiW = 0 := by change (0 * den) / Q192 = 0; simp
            have hB0 : B = 0 := by omega
            rw [hB0, Nat.mul_zero, divCeil, Nat.zero_add, Nat.div_eq_of_lt (by omega)]; simp
  · have hc : cap = 0 := Nat.eq_of_beq_eq_true hc0
    have he : exp = 0 := Nat.eq_of_beq_eq_true h
    subst hc; subst he; rfl

noncomputable def checkEntry (tb : FarContext) (late : Tab Nat) (mask : Nat) (t : Pairing)
    (es : List Nat) : Bool :=
  bindN t.1 fun q =>
  let fc := tb.retarget q
  let expChunk := splitChunk 200 4 (mkMasks 200 4) t.2
  es.all fun e => (List.range 5).all fun d =>
    bindN (Nat.add (Nat.mul 5 e) d) fun idx =>
    bindN (match Nat.blt idx 256 with
      | true => getChunkAux 200 mask 4 expChunk idx
      | false => lane 200 t.2 idx) fun exp =>
    bindN (fmax 2 (Nat.sub q d)) fun m =>
    match Nat.blt e 28 with
    | true => checkBest fc e m (fc.wide256Fast e m) exp
    | false => Nat.beq (getWideLate late mask e m false) exp

noncomputable def test (hi : Nat) (ts : List Pairing) (es : List Nat) : Bool :=
  let tb := buildFarBase hi
  let lc := splitChunk 200 7 (mkMasks 200 7) wideLatePack
  bindN (Nat.sub (Nat.shiftLeft 1 200) 1) fun mask =>
  ts.all fun t => checkEntry tb lc mask t es

theorem original {hi : Nat} {ts : List Pairing} {es : List Nat} (h : test hi ts es = true) :
    AggregateGeometry.Far.strip hi ts es = true := by
  unfold test checkEntry at h
  unfold AggregateGeometry.Far.strip AggregateGeometry.Far.actual expected
  simp only [bindN_eq, List.all_eq_true] at h ⊢
  intro t ht e he d hd
  have h1 := h t ht e he d hd
  set idx := Nat.add (Nat.mul 5 e) d
  have hexp : (match Nat.blt idx 256 with
      | true => getChunkAux 200 (Nat.sub (Nat.shiftLeft 1 200) 1) 4 (splitChunk 200 4 (mkMasks 200 4) t.2) idx
      | false => lane 200 t.2 idx) = lane 200 t.2 idx := by
    cases hlt : Nat.blt idx 256 with
    | false => rfl
    | true => exact getChunkAux_splitChunk 200 4 t.2 idx (Nat.blt_eq.mp hlt)
  rw [hexp] at h1
  cases he28 : Nat.blt e 28 <;> simp only [he28] at h1 ⊢
  · exact h1
  · exact Nat.beq_eq.mpr (checkBest_sound _ _ _ _ _ h1)

theorem sub {hi : Nat} {ts : List Pairing} {es ds : List Nat}
    (h : test hi ts es = true) (hsub : ∀ e ∈ ds, e ∈ es) :
    AggregateGeometry.Far.strip hi ts ds = true := by
  have hall := original h
  unfold AggregateGeometry.Far.strip at hall ⊢
  simp only [bindN_eq, List.all_eq_true] at hall ⊢
  intro t ht e he d hd
  exact hall t ht e (hsub e he) d hd

end FastGridFarV2

/-! ## Part 2: FastGridIndexV2 -/

namespace FastGridIndexV2
open A156.RowsClosed.Calendar8.Grid A156.RowsClosed.WindowGeom A156.RowsClosed.Window
open AggregateGeometry.Side (Triple expected)

def increase (z v : Nat) := Nat.add z (Nat.sub v z)

theorem increase_eq (z v : Nat) : increase z v = max z v := by
  change z + (v - z) = max z v; omega

def liftConst (a b : Nat) : Nat :=
  Nat.sub (Nat.add (Nat.mul Q192 (Nat.sub b a)) b) 1

def liftMass (tc : TwoContext) (x n : Nat) : Nat :=
  match Nat.beq n 0 with
  | true => x
  | false =>
    match Nat.beq x Q192 with
    | true => Q192
    | false =>
      bindN (tc.pow1018.get n) fun a =>
      bindN (tc.pow1020.get n) fun b =>
      Nat.div (Nat.add (Nat.mul x a) (liftConst a b)) b

def PowOk (hi : Nat) (tc : TwoContext) : Prop :=
  ∀ n ≤ hi, tc.pow1018.get n = (D1020 - 2) ^ n ∧ tc.pow1020.get n = D1020 ^ n

theorem buildTwoBase_powOk (hi : Nat) (hhi : hi < 128) (q : Nat) :
    PowOk hi ((buildTwoBase hi).retarget q) := by
  intro n hn
  unfold TwoContext.retarget buildTwoBase
  simp only [bindN_eq]
  exact ⟨buildPowTab_get (D1020 - 2) hi n hhi hn, buildPowTab_get D1020 hi n hhi hn⟩

theorem liftMass_eq {hi : Nat} {tc : TwoContext} (hpow : PowOk hi tc) {x n : Nat} (hn : n ≤ hi) :
    liftMass tc x n = tc.boost x n := by
  unfold liftMass liftConst TwoContext.boost fdivCeil
  simp only [bindN_eq]
  have ⟨ha, hb⟩ := hpow n hn
  have hpos : 0 < tc.pow1020.get n := by rw [hb]; exact Nat.pow_pos (by decide)
  have hab : tc.pow1018.get n ≤ tc.pow1020.get n := by rw [ha, hb]; exact Nat.pow_le_pow_left (by decide) n
  cases hn0 : Nat.beq n 0 with
  | true =>
    have h0 : n = 0 := Nat.eq_of_beq_eq_true hn0
    subst h0
    rw [ha, hb]; simp; change x = x / 1; exact (Nat.div_one x).symm
  | false =>
    cases hxQ : Nat.beq x Q192 with
    | false =>
      dsimp only
      congr 1
      change x * tc.pow1018.get n + (Q192 * (tc.pow1020.get n - tc.pow1018.get n) + tc.pow1020.get n - 1) =
        x * tc.pow1018.get n + Q192 * (tc.pow1020.get n - tc.pow1018.get n) + tc.pow1020.get n - 1
      omega
    | true =>
      have hx : x = Q192 := Nat.eq_of_beq_eq_true hxQ
      subst hx
      dsimp only
      change Q192 = (Q192 * tc.pow1018.get n + Q192 * (tc.pow1020.get n - tc.pow1018.get n) + tc.pow1020.get n - 1) / tc.pow1020.get n
      have hsum : Q192 * tc.pow1018.get n + Q192 * (tc.pow1020.get n - tc.pow1018.get n) = Q192 * tc.pow1020.get n := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hab]
      rw [hsum]
      have heq : Q192 * tc.pow1020.get n + tc.pow1020.get n - 1 = (tc.pow1020.get n - 1) + Q192 * tc.pow1020.get n := by omega
      rw [heq, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]

theorem liftMass_eq_boost {hi : Nat} {tc : TwoContext} (hpow : PowOk hi tc) {x n : Nat} (hn : n ≤ hi) :
    liftMass tc x n = twosideBoost x n := by
  rw [liftMass_eq hpow hn]
  unfold TwoContext.boost twosideBoost
  rw [fdivCeil_eq]
  have ⟨ha, hb⟩ := hpow n hn
  rw [ha, hb]; rfl

theorem liftMass_x_mono {hi : Nat} {tc : TwoContext} (hpow : PowOk hi tc)
    {x1 x2 n : Nat} (hn : n ≤ hi) (hx : x1 ≤ x2) :
    liftMass tc x1 n ≤ liftMass tc x2 n := by
  rw [liftMass_eq_boost hpow hn, liftMass_eq_boost hpow hn]
  unfold twosideBoost
  exact divCeil_mono (Nat.add_le_add_right (Nat.mul_le_mul_right _ hx) _)

theorem liftMass_n_mono {hi : Nat} {tc : TwoContext} (hpow : PowOk hi tc)
    {p n1 n2 : Nat} (hp : p ≤ Q192) (hn12 : n1 ≤ n2) (hn2 : n2 ≤ hi) :
    liftMass tc p n1 ≤ liftMass tc p n2 := by
  rw [liftMass_eq_boost hpow (Nat.le_trans hn12 hn2), liftMass_eq_boost hpow hn2]
  unfold twosideBoost
  have hpos1 : 0 < D1020 ^ n1 := Nat.pow_pos (by decide)
  have hpos2 : 0 < D1020 ^ n2 := Nat.pow_pos (by decide)
  rw [divCeil_le_iff' hpos1]
  have h2 : p * (D1020 - 2) ^ n2 + Q192 * (D1020 ^ n2 - (D1020 - 2) ^ n2) ≤
      divCeil (p * (D1020 - 2) ^ n2 + Q192 * (D1020 ^ n2 - (D1020 - 2) ^ n2)) (D1020 ^ n2) * D1020 ^ n2 :=
    (divCeil_le_iff' hpos2).mp (Nat.le_refl _)
  have hcross : (p * (D1020 - 2) ^ n1 + Q192 * (D1020 ^ n1 - (D1020 - 2) ^ n1)) * D1020 ^ n2 ≤
      (p * (D1020 - 2) ^ n2 + Q192 * (D1020 ^ n2 - (D1020 - 2) ^ n2)) * D1020 ^ n1 := by
    have ha_le1 : (D1020 - 2) ^ n1 ≤ D1020 ^ n1 := Nat.pow_le_pow_left (by decide) n1
    have ha_le2 : (D1020 - 2) ^ n2 ≤ D1020 ^ n2 := Nat.pow_le_pow_left (by decide) n2
    have hab : (D1020 - 2) ^ n2 * D1020 ^ n1 ≤ (D1020 - 2) ^ n1 * D1020 ^ n2 := by
      have hsplit : n2 = n1 + (n2 - n1) := (Nat.add_sub_cancel' hn12).symm
      conv => lhs; rw [hsplit, Nat.pow_add]
      conv => rhs; rw [hsplit, Nat.pow_add]
      have hdiff : (D1020 - 2) ^ (n2 - n1) ≤ D1020 ^ (n2 - n1) := Nat.pow_le_pow_left (by decide) _
      have h1 : (D1020 - 2) ^ n1 * (D1020 - 2) ^ (n2 - n1) * D1020 ^ n1 =
          ((D1020 - 2) ^ n1 * D1020 ^ n1) * (D1020 - 2) ^ (n2 - n1) := by ac_rfl
      have h2' : (D1020 - 2) ^ n1 * (D1020 ^ n1 * D1020 ^ (n2 - n1)) =
          ((D1020 - 2) ^ n1 * D1020 ^ n1) * D1020 ^ (n2 - n1) := by ac_rfl
      rw [h1, h2']
      exact Nat.mul_le_mul_left _ hdiff
    have hid : ∀ a b c, a ≤ b → p ≤ Q192 →
        (p * a + Q192 * (b - a)) * c + (Q192 - p) * (a * c) = Q192 * (b * c) := by
      intro a b c hab' hp'
      rw [Nat.add_mul, Nat.mul_sub, Nat.sub_mul, Nat.mul_assoc p a c, Nat.mul_assoc Q192 a c,
          Nat.mul_assoc Q192 b c, Nat.sub_mul Q192 p (a * c)]
      have hle1 : Q192 * (a * c) ≤ Q192 * (b * c) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right c hab')
      have hle2 : p * (a * c) ≤ Q192 * (a * c) := Nat.mul_le_mul_right _ hp'
      omega
    have hl := hid ((D1020 - 2) ^ n1) (D1020 ^ n1) (D1020 ^ n2) ha_le1 hp
    have hr := hid ((D1020 - 2) ^ n2) (D1020 ^ n2) (D1020 ^ n1) ha_le2 hp
    rw [Nat.mul_comm (D1020 ^ n2) (D1020 ^ n1)] at hr
    have hdiff_le := Nat.mul_le_mul_left (Q192 - p) hab
    omega
  have hmul := Nat.le_trans hcross (Nat.mul_le_mul_right (D1020 ^ n1) h2)
  rw [Nat.mul_right_comm] at hmul
  exact Nat.le_of_mul_le_mul_right hmul hpos2

private theorem ownGo_le_best (tc : TwoContext) (side n k d : Nat) :
    ∀ best ps, ∀ p ∈ tc.ownGo side n k d best ps, p.1 ≤ best := by
  intro best ps
  induction ps generalizing best with
  | nil => intro _ h; cases h
  | cons q0 rest ih =>
    obtain ⟨w, cap⟩ := q0
    intro p hp
    unfold TwoContext.ownGo at hp
    rw [bindN_eq] at hp
    have hstep_le : (match Nat.blt 0 w && Nat.blt 0 best with
      | true =>
        let pts := match Nat.ble k 1024 with
          | true =>
            let pt := match Nat.beq side 0 with
              | true => (tc.ptsTab0.get n).get w
              | false => (tc.ptsTab1.get n).get w
            getChunkAux tc.L tc.laneMask 7 pt k
          | false => 0
        let mult := match Nat.beq side 0 with
          | true => tc.pow3.get w
          | false => tc.pow2.get w
        fmin best (fdivCeil (Nat.mul Q192 pts) (Nat.mul d mult))
      | false => best) ≤ best := by
      cases Nat.blt 0 w && Nat.blt 0 best <;> dsimp only
      · exact Nat.le_refl _
      · rw [fmin_eq]; exact Nat.min_le_left _ _
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hstep_le
    · exact Nat.le_trans (ih _ p hp') hstep_le

private theorem ownGo_cap_mem (tc : TwoContext) (side n k d : Nat) :
    ∀ best ps M, (∀ q0 ∈ ps, q0.2 ≤ M) → ∀ p ∈ tc.ownGo side n k d best ps, p.2 ≤ M := by
  intro best ps M
  induction ps generalizing best with
  | nil => intro _ _ h; cases h
  | cons q0 rest ih =>
    obtain ⟨w, cap⟩ := q0
    intro hall p hp
    unfold TwoContext.ownGo at hp; rw [bindN_eq] at hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hall (w, cap) (by simp)
    · exact ih _ (fun x hx => hall x (List.mem_cons_of_mem _ hx)) p hp'

private def pairMax (tc : TwoContext) (xs ys : List (Nat × Nat)) (z : Nat) : Nat :=
  xs.foldl (fun z1 (x, a) =>
    ys.foldl (fun z2' (y, b) => max z2' (tc.boost x b * tc.boost y a)) z1) z

private theorem pairMax_init (tc : TwoContext) (xs ys : List (Nat × Nat)) (z : Nat) :
    pairMax tc xs ys z = max z (pairMax tc xs ys 0) := by
  have hinner : ∀ (rs : List (Nat × Nat)) (x a z : Nat),
      rs.foldl (fun z2' (y, b) => max z2' (tc.boost x b * tc.boost y a)) z =
      max z (rs.foldl (fun z2' (y, b) => max z2' (tc.boost x b * tc.boost y a)) 0) := by
    intro rs x a; induction rs with
    | nil => intro z; simp
    | cons p ps ih =>
      obtain ⟨y, b⟩ := p; intro z
      simp only [List.foldl_cons, Nat.zero_max]
      rw [ih (max z _), ih (tc.boost x b * tc.boost y a), Nat.max_assoc]
  unfold pairMax
  induction xs generalizing z with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨x, a⟩ := p
    simp only [List.foldl_cons]
    rw [hinner ys x a z, ih, ih (ys.foldl _ 0), Nat.max_assoc]

private theorem pairMax_le_iff (tc : TwoContext) (xs ys : List (Nat × Nat)) (M : Nat) :
    pairMax tc xs ys 0 ≤ M ↔
    ∀ p ∈ xs, ∀ q ∈ ys, tc.boost p.1 q.2 * tc.boost q.1 p.2 ≤ M := by
  have hinner : ∀ (rs : List (Nat × Nat)) (x a z : Nat),
      rs.foldl (fun z2' (y, b) => max z2' (tc.boost x b * tc.boost y a)) z ≤ M ↔
      z ≤ M ∧ ∀ q ∈ rs, tc.boost x q.2 * tc.boost q.1 a ≤ M := by
    intro rs x a; induction rs with
    | nil => intro z; simp
    | cons q qs ih =>
      obtain ⟨y, b⟩ := q; intro z
      simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
      rw [ih (max z _), Nat.max_le]
      tauto
  unfold pairMax
  have haux : ∀ (ls : List (Nat × Nat)) (z : Nat),
      ls.foldl (fun z1 (x, a) => ys.foldl (fun z2' (y, b) => max z2' (tc.boost x b * tc.boost y a)) z1) z ≤ M ↔
      z ≤ M ∧ ∀ p ∈ ls, ∀ q ∈ ys, tc.boost p.1 q.2 * tc.boost q.1 p.2 ≤ M := by
    intro ls; induction ls with
    | nil => intro z; simp
    | cons p ps ih =>
      obtain ⟨x, a⟩ := p; intro z
      simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
      rw [ih, hinner]
      tauto
  have := haux xs 0
  simp only [Nat.zero_le, true_and] at this
  exact this

private def stepVal (tc : TwoContext) (need : Tab Nat) (m i : Nat) : Nat :=
  let j := Nat.sub m i
  let k := need.get (Nat.sub tc.q j)
  let l := need.get (Nat.sub tc.q i)
  let s0 := match Nat.ble k 1024 with
    | true => getChunkAux tc.L tc.laneMask 7 (tc.strongChunk0.get i) k
    | false => 0
  let s1 := match Nat.ble l 1024 with
    | true => getChunkAux tc.L tc.laneMask 7 (tc.strongChunk1.get j) l
    | false => 0
  let di := tc.pow1020.get i
  let dj := tc.pow1020.get j
  let u := divCeil (Q192 * s0) di
  let v := divCeil (Q192 * s1) dj
  pairMax tc (tc.ownGo 0 i k di u (twosideBands i)) (tc.ownGo 1 j l dj v (twosideBands j)) 0

private theorem stepVal_le_top {hi : Nat} {tc : TwoContext} (hpow : PowOk hi tc)
    {need : Tab Nat} {m i : Nat} (hi_le : i ≤ hi) (hj_le : m - i ≤ hi)
    (huQ : divCeil (Q192 * (match Nat.ble (need.get (Nat.sub tc.q (Nat.sub m i))) 1024 with
      | true => getChunkAux tc.L tc.laneMask 7 (tc.strongChunk0.get i) (need.get (Nat.sub tc.q (Nat.sub m i)))
      | false => 0)) (tc.pow1020.get i) ≤ Q192)
    (hvQ : divCeil (Q192 * (match Nat.ble (need.get (Nat.sub tc.q i)) 1024 with
      | true => getChunkAux tc.L tc.laneMask 7 (tc.strongChunk1.get (Nat.sub m i)) (need.get (Nat.sub tc.q i))
      | false => 0)) (tc.pow1020.get (Nat.sub m i)) ≤ Q192) :
    let j := Nat.sub m i
    let k := need.get (Nat.sub tc.q j)
    let l := need.get (Nat.sub tc.q i)
    let u := divCeil (Q192 * (match Nat.ble k 1024 with | true => getChunkAux tc.L tc.laneMask 7 (tc.strongChunk0.get i) k | false => 0)) (tc.pow1020.get i)
    let v := divCeil (Q192 * (match Nat.ble l 1024 with | true => getChunkAux tc.L tc.laneMask 7 (tc.strongChunk1.get j) l | false => 0)) (tc.pow1020.get j)
    stepVal tc need m i ≤ tc.boost u j * tc.boost v i := by
  dsimp only
  unfold stepVal
  rw [pairMax_le_iff]
  intro p hp q hq
  have hx := ownGo_le_best tc 0 i _ _ _ _ p hp
  have hy := ownGo_le_best tc 1 (m - i) _ _ _ _ q hq
  have ha := ownGo_cap_mem tc 0 i _ _ _ _ i (twosideBands_cap_le i) p hp
  have hb := ownGo_cap_mem tc 1 (m - i) _ _ _ _ (m - i) (twosideBands_cap_le (m - i)) q hq
  rw [show Nat.sub m i = m - i from rfl, ← liftMass_eq hpow (Nat.le_trans hb hj_le), ← liftMass_eq hpow (Nat.le_trans ha hi_le),
      ← liftMass_eq hpow hj_le, ← liftMass_eq hpow hi_le]
  exact Nat.mul_le_mul
    (Nat.le_trans (liftMass_n_mono hpow (Nat.le_trans hx huQ) hb hj_le) (liftMass_x_mono hpow hj_le hx))
    (Nat.le_trans (liftMass_n_mono hpow (Nat.le_trans hy hvQ) ha hi_le) (liftMass_x_mono hpow hi_le hy))

private theorem twosideStep_eq_stepVal {hi : Nat} {tc : TwoContext} (hpow : PowOk hi tc)
    {need : Tab Nat} {m cap z i : Nat} (hi_le : i ≤ hi) (hj_le : m - i ≤ hi)
    (huQ : divCeil (Q192 * (match Nat.ble (need.get (Nat.sub tc.q (Nat.sub m i))) 1024 with
      | true => getChunkAux tc.L tc.laneMask 7 (tc.strongChunk0.get i) (need.get (Nat.sub tc.q (Nat.sub m i)))
      | false => 0)) (tc.pow1020.get i) ≤ Q192)
    (hvQ : divCeil (Q192 * (match Nat.ble (need.get (Nat.sub tc.q i)) 1024 with
      | true => getChunkAux tc.L tc.laneMask 7 (tc.strongChunk1.get (Nat.sub m i)) (need.get (Nat.sub tc.q i))
      | false => 0)) (tc.pow1020.get (Nat.sub m i)) ≤ Q192) :
    tc.twosideStep need m cap z i = if cap ≤ z then z else max z (stepVal tc need m i) := by
  unfold TwoContext.twosideStep
  rw [bindN_eq]
  cases hc : Nat.ble cap z <;> dsimp only
  · have hnc : ¬ cap ≤ z := by intro h0; have := Nat.ble_eq.mpr h0; rw [hc] at this; cases this
    rw [if_neg hnc]
    simp only [bindN_eq, fdivCeil_eq]
    set j := Nat.sub m i
    set k := need.get (Nat.sub tc.q j)
    set l := need.get (Nat.sub tc.q i)
    set di := tc.pow1020.get i
    set dj := tc.pow1020.get j
    set u := divCeil (Q192 * (match Nat.ble k 1024 with | true => getChunkAux tc.L tc.laneMask 7 (tc.strongChunk0.get i) k | false => 0)) di
    set v := divCeil (Q192 * (match Nat.ble l 1024 with | true => getChunkAux tc.L tc.laneMask 7 (tc.strongChunk1.get j) l | false => 0)) dj
    cases hskip : Nat.ble (tc.boost u j * tc.boost v i) z <;> dsimp only
    · have hfold : ∀ (ls rs : List (Nat × Nat)) (z0 : Nat),
          ls.foldl (fun z1 (x, a) => rs.foldl (fun z2' (y, b) =>
            fmax z2' (Nat.mul (tc.boost x b) (tc.boost y a))) z1) z0 =
          pairMax tc ls rs z0 := by
        intro ls rs; induction ls with
        | nil => intro _; rfl
        | cons p ps ihl =>
          obtain ⟨x, a⟩ := p; intro z0
          simp only [List.foldl_cons, pairMax]
          have hin : ∀ (rs' : List (Nat × Nat)) (z' : Nat),
              rs'.foldl (fun z2' (y, b) => fmax z2' (Nat.mul (tc.boost x b) (tc.boost y a))) z' =
              rs'.foldl (fun z2' (y, b) => max z2' (tc.boost x b * tc.boost y a)) z' := by
            intro rs'; induction rs' with
            | nil => intro _; rfl
            | cons q' qs' ihr =>
              obtain ⟨y, b⟩ := q'; intro z'
              rw [List.foldl_cons, List.foldl_cons]
              dsimp only; rw [fmax_eq]; exact ihr _
          rw [hin rs z0]; exact ihl _
      rw [hfold, pairMax_init]; rfl
    · have hle : tc.boost u j * tc.boost v i ≤ z := Nat.ble_eq.mp hskip
      have htop := stepVal_le_top hpow hi_le hj_le huQ hvQ
      dsimp only at htop
      exact (Nat.max_eq_left (Nat.le_trans htop hle)).symm
  · rw [if_pos (Nat.ble_eq.mp hc)]

/-- Lazy upper-bound filter for side 0: skips `ptsTab0` whenever `liftMass best j * liftMass v cap ≤ T`,
    reuses `mvi = liftMass tc v i`, skips `liftMass` when `best' = best`, and terminates early when `mb' * mvi ≤ T`. -/
def ownGoUpper0 (tc : TwoContext) (i j k di v mvi T : Nat) :
    Nat → Nat → List (Nat × Nat) → List (Nat × Nat)
  | _, _, [] => []
  | best, mb, (w, cap) :: rest =>
    match Nat.ble (Nat.mul mb (liftMass tc v cap)) T with
    | true => ownGoUpper0 tc i j k di v mvi T best mb rest
    | false =>
      let best' := match Nat.blt 0 w && Nat.blt 0 best with
        | true =>
          let pts := match Nat.ble k 1024 with
            | true => getChunkAux tc.L tc.laneMask 7 ((tc.ptsTab0.get i).get w) k
            | false => 0
          fmin best (fdivCeil (Nat.mul Q192 pts) (Nat.mul di (tc.pow3.get w)))
        | false => best
      bindN best' fun best' =>
      match Nat.beq best' best with
      | true => (best, cap) :: ownGoUpper0 tc i j k di v mvi T best mb rest
      | false =>
        let mb' := liftMass tc best' j
        bindN mb' fun mb' =>
        match Nat.ble (Nat.mul mb' mvi) T with
        | true => []
        | false =>
          match Nat.ble (Nat.mul mb' (liftMass tc v cap)) T with
          | true => ownGoUpper0 tc i j k di v mvi T best' mb' rest
          | false => (best', cap) :: ownGoUpper0 tc i j k di v mvi T best' mb' rest

private theorem ownGoUpper0_sound {hi : Nat} {tc : TwoContext} (hpow : PowOk hi tc)
    {i j k di v T : Nat} (hi_le : i ≤ hi) (hj_le : j ≤ hi) (hvQ : v ≤ Q192) :
    ∀ (ps : List (Nat × Nat)) (br ba : Nat),
      (∀ q0 ∈ ps, q0.2 ≤ i) → br ≤ ba → ba ≤ Q192 →
      (∀ p ∈ ownGoUpper0 tc i j k di v (liftMass tc v i) T ba (liftMass tc ba j) ps, p.1 ≤ Q192 ∧ p.2 ≤ i) ∧
      (∀ p ∈ tc.ownGo 0 i k di br ps, ∀ y b, y ≤ v → b ≤ j →
        tc.boost p.1 b * tc.boost y p.2 ≤ T ∨
        ∃ p' ∈ ownGoUpper0 tc i j k di v (liftMass tc v i) T ba (liftMass tc ba j) ps, p.1 ≤ p'.1 ∧ p.2 = p'.2) := by
  intro ps; induction ps with
  | nil => intro _ _ _ _ _; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | cons q0 rest ih =>
    obtain ⟨w, cap⟩ := q0
    intro br ba hall hle hbaQ
    have hcap_le : cap ≤ i := hall (w, cap) (by simp)
    have hrest : ∀ q' ∈ rest, q'.2 ≤ i := fun q' hq' => hall q' (List.mem_cons_of_mem _ hq')
    set val := fdivCeil (Nat.mul Q192 (match Nat.ble k 1024 with
        | true => getChunkAux tc.L tc.laneMask 7 ((tc.ptsTab0.get i).get w) k
        | false => 0)) (Nat.mul di (tc.pow3.get w))
    set br' := match Nat.blt 0 w && Nat.blt 0 br with | true => fmin br val | false => br
    set ba' := match Nat.blt 0 w && Nat.blt 0 ba with | true => fmin ba val | false => ba
    have hbr'_le_br : br' ≤ br := by
      dsimp only [br']; cases Nat.blt 0 w && Nat.blt 0 br <;> simp [fmin_eq]
    have hba'_le_ba : ba' ≤ ba := by
      dsimp only [ba']; cases Nat.blt 0 w && Nat.blt 0 ba <;> simp [fmin_eq]
    have hbr'_le_ba' : br' ≤ ba' := by
      dsimp only [br', ba']
      cases hw : Nat.blt 0 w <;> simp only [Bool.false_and, Bool.true_and]
      · exact hle
      · cases hbr0 : Nat.blt 0 br <;> cases hba0 : Nat.blt 0 ba <;> simp only [fmin_eq]
        · exact hle
        · have : br = 0 := by
            have : ¬ 0 < br := by intro h0; have := Nat.blt_eq.mpr h0; rw [hbr0] at this; cases this
            omega
          omega
        · have : 0 < br := Nat.blt_eq.mp hbr0
          have : ¬ 0 < ba := by intro h0; have := Nat.blt_eq.mpr h0; rw [hba0] at this; cases this
          omega
        · omega
    have hown_eq : tc.ownGo 0 i k di br ((w, cap) :: rest) = (br', cap) :: tc.ownGo 0 i k di br' rest := by
      conv => lhs; unfold TwoContext.ownGo
      rw [bindN_eq]; rfl
    have hbound : ∀ x a y b B, x ≤ B → B ≤ Q192 → a ≤ i → y ≤ v → b ≤ j →
        liftMass tc B j * liftMass tc v a ≤ T → tc.boost x b * tc.boost y a ≤ T := by
      intro x a y b B hxB hBQ ha_i hy_v hb_j hT
      rw [← liftMass_eq hpow (Nat.le_trans hb_j hj_le), ← liftMass_eq hpow (Nat.le_trans ha_i hi_le)]
      have h1 := Nat.le_trans (liftMass_n_mono hpow (Nat.le_trans hxB hBQ) hb_j hj_le) (liftMass_x_mono hpow hj_le hxB)
      have h2 := liftMass_x_mono hpow (Nat.le_trans ha_i hi_le) hy_v
      exact Nat.le_trans (Nat.mul_le_mul h1 h2) hT
    unfold ownGoUpper0
    cases hskip : Nat.ble (liftMass tc ba j * liftMass tc v cap) T <;> dsimp only
    · simp only [bindN_eq]
      change (∀ p ∈ (match Nat.beq ba' ba with
          | true => (ba, cap) :: ownGoUpper0 tc i j k di v (liftMass tc v i) T ba (liftMass tc ba j) rest
          | false => match Nat.ble (liftMass tc ba' j * liftMass tc v i) T with
            | true => []
            | false => match Nat.ble (liftMass tc ba' j * liftMass tc v cap) T with
              | true => ownGoUpper0 tc i j k di v (liftMass tc v i) T ba' (liftMass tc ba' j) rest
              | false => (ba', cap) :: ownGoUpper0 tc i j k di v (liftMass tc v i) T ba' (liftMass tc ba' j) rest),
          p.1 ≤ Q192 ∧ p.2 ≤ i) ∧ _
      have ⟨hih_ok, hih_cov⟩ := ih br' ba' hrest hbr'_le_ba' (Nat.le_trans hba'_le_ba hbaQ)
      cases hsame : Nat.beq ba' ba <;> dsimp only
      · cases hstop : Nat.ble (liftMass tc ba' j * liftMass tc v i) T <;> dsimp only
        · cases hdrop : Nat.ble (liftMass tc ba' j * liftMass tc v cap) T <;> dsimp only
          · refine ⟨fun p hp => ?_, fun p hp y b hy hb => ?_⟩
            · rcases List.mem_cons.mp hp with rfl | hp'
              · exact ⟨Nat.le_trans hba'_le_ba hbaQ, hcap_le⟩
              · exact hih_ok p hp'
            · rw [hown_eq] at hp
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact Or.inr ⟨(ba', cap), List.mem_cons_self, hbr'_le_ba', rfl⟩
              · rcases hih_cov p hp' y b hy hb with hleT | ⟨p', hp', h1, h2⟩
                · exact Or.inl hleT
                · exact Or.inr ⟨p', List.mem_cons_of_mem _ hp', h1, h2⟩
          · refine ⟨hih_ok, fun p hp y b hy hb => ?_⟩
            rw [hown_eq] at hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact Or.inl (hbound br' cap y b ba' hbr'_le_ba' (Nat.le_trans hba'_le_ba hbaQ) hcap_le hy hb (Nat.ble_eq.mp hdrop))
            · exact hih_cov p hp' y b hy hb
        · refine ⟨fun _ h => (by cases h), fun p hp y b hy hb => Or.inl ?_⟩
          rw [hown_eq] at hp
          have hT := Nat.ble_eq.mp hstop
          have hba'Q : ba' ≤ Q192 := Nat.le_trans hba'_le_ba hbaQ
          rcases List.mem_cons.mp hp with rfl | hp'
          · have hcap_mono := liftMass_n_mono hpow hvQ hcap_le hi_le
            exact hbound br' cap y b ba' hbr'_le_ba' hba'Q hcap_le hy hb
              (Nat.le_trans (Nat.mul_le_mul_left _ hcap_mono) hT)
          · have hx := Nat.le_trans (ownGo_le_best tc 0 i k di br' rest p hp') hbr'_le_ba'
            have ha := ownGo_cap_mem tc 0 i k di br' rest i hrest p hp'
            have ha_mono := liftMass_n_mono hpow hvQ ha hi_le
            exact hbound p.1 p.2 y b ba' hx hba'Q ha hy hb
              (Nat.le_trans (Nat.mul_le_mul_left _ ha_mono) hT)
      · have hba_eq : ba' = ba := Nat.eq_of_beq_eq_true hsame
        rw [hba_eq] at hih_ok hih_cov hbr'_le_ba'
        refine ⟨fun p hp => ?_, fun p hp y b hy hb => ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact ⟨hbaQ, hcap_le⟩
          · exact hih_ok p hp'
        · rw [hown_eq] at hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact Or.inr ⟨(ba, cap), List.mem_cons_self, hbr'_le_ba', rfl⟩
          · rcases hih_cov p hp' y b hy hb with hleT | ⟨p', hp', h1, h2⟩
            · exact Or.inl hleT
            · exact Or.inr ⟨p', List.mem_cons_of_mem _ hp', h1, h2⟩
    · have ⟨hih_ok, hih_cov⟩ := ih br' ba hrest (Nat.le_trans hbr'_le_br hle) hbaQ
      refine ⟨hih_ok, fun p hp y b hy hb => ?_⟩
      rw [hown_eq] at hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact Or.inl (hbound br' cap y b ba (Nat.le_trans hbr'_le_br hle) hbaQ hcap_le hy hb (Nat.ble_eq.mp hskip))
      · exact hih_cov p hp' y b hy hb

def checkXsAgainst (tc : TwoContext) (xs' : List (Nat × Nat)) (cap y T : Nat) : Bool :=
  xs'.all fun (x, a) => Nat.ble (Nat.mul (liftMass tc x cap) (liftMass tc y a)) T

def ownGoCheck1 (tc : TwoContext) (j l dj : Nat) (xs' : List (Nat × Nat)) (T : Nat) :
    Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | best, (w, cap) :: rest =>
    match checkXsAgainst tc xs' cap best T with
    | true => ownGoCheck1 tc j l dj xs' T best rest
    | false =>
      let best' := match Nat.blt 0 w && Nat.blt 0 best with
        | true =>
          let pts := match Nat.ble l 1024 with
            | true => getChunkAux tc.L tc.laneMask 7 ((tc.ptsTab1.get j).get w) l
            | false => 0
          fmin best (fdivCeil (Nat.mul Q192 pts) (Nat.mul dj (tc.pow2.get w)))
        | false => best
      bindN best' fun best' =>
      match Nat.beq best' best with
      | true => false
      | false =>
        match checkXsAgainst tc xs' cap best' T with
        | false => false
        | true =>
          match checkXsAgainst tc xs' j best' T with
          | true => true
          | false => ownGoCheck1 tc j l dj xs' T best' rest

private theorem ownGoCheck1_sound {hi : Nat} {tc : TwoContext} (hpow : PowOk hi tc)
    {i j l dj T : Nat} {xs' : List (Nat × Nat)}
    (hi_le : i ≤ hi) (hj_le : j ≤ hi) (hxs : ∀ p ∈ xs', p.1 ≤ Q192 ∧ p.2 ≤ i) :
    ∀ (ps : List (Nat × Nat)) (br ba : Nat),
      (∀ q0 ∈ ps, q0.2 ≤ j) → br ≤ ba →
      ownGoCheck1 tc j l dj xs' T ba ps = true →
      ∀ q ∈ tc.ownGo 1 j l dj br ps, ∀ p' ∈ xs', tc.boost p'.1 q.2 * tc.boost q.1 p'.2 ≤ T := by
  intro ps; induction ps with
  | nil => intro _ _ _ _ _ _ hq; cases hq
  | cons q0 rest ih =>
    obtain ⟨w, cap⟩ := q0
    intro br ba hall hle hok
    have hcap_le : cap ≤ j := hall (w, cap) (by simp)
    have hrest : ∀ q' ∈ rest, q'.2 ≤ j := fun q' hq' => hall q' (List.mem_cons_of_mem _ hq')
    set val := fdivCeil (Nat.mul Q192 (match Nat.ble l 1024 with
        | true => getChunkAux tc.L tc.laneMask 7 ((tc.ptsTab1.get j).get w) l
        | false => 0)) (Nat.mul dj (tc.pow2.get w))
    set br' := match Nat.blt 0 w && Nat.blt 0 br with | true => fmin br val | false => br
    set ba' := match Nat.blt 0 w && Nat.blt 0 ba with | true => fmin ba val | false => ba
    have hbr'_le_br : br' ≤ br := by
      dsimp only [br']; cases Nat.blt 0 w && Nat.blt 0 br <;> simp [fmin_eq]
    have hbr'_le_ba' : br' ≤ ba' := by
      dsimp only [br', ba']
      cases hw : Nat.blt 0 w <;> simp only [Bool.false_and, Bool.true_and]
      · exact hle
      · cases hbr0 : Nat.blt 0 br <;> cases hba0 : Nat.blt 0 ba <;> simp only [fmin_eq]
        · exact hle
        · have : br = 0 := by
            have : ¬ 0 < br := by intro h0; have := Nat.blt_eq.mpr h0; rw [hbr0] at this; cases this
            omega
          omega
        · have : 0 < br := Nat.blt_eq.mp hbr0
          have : ¬ 0 < ba := by intro h0; have := Nat.blt_eq.mpr h0; rw [hba0] at this; cases this
          omega
        · omega
    have hown_eq : tc.ownGo 1 j l dj br ((w, cap) :: rest) = (br', cap) :: tc.ownGo 1 j l dj br' rest := by
      conv => lhs; unfold TwoContext.ownGo
      rw [bindN_eq]; rfl
    have hcheck_le : ∀ (c y1 y2 : Nat), c ≤ j → y1 ≤ y2 → checkXsAgainst tc xs' c y2 T = true →
        ∀ p' ∈ xs', tc.boost p'.1 c * tc.boost y1 p'.2 ≤ T := by
      intro c y1 y2 hc hy hchk p' hp'
      have ⟨_, ha_i⟩ := hxs p' hp'
      have hT := Nat.ble_eq.mp (List.all_eq_true.mp hchk p' hp')
      rw [← liftMass_eq hpow (Nat.le_trans hc hj_le), ← liftMass_eq hpow (Nat.le_trans ha_i hi_le)]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (liftMass_x_mono hpow (Nat.le_trans ha_i hi_le) hy)) hT
    unfold ownGoCheck1 at hok
    cases hskip : checkXsAgainst tc xs' cap ba T <;> simp only [hskip] at hok
    · rw [bindN_eq] at hok
      change (match Nat.beq ba' ba with
        | true => false
        | false => match checkXsAgainst tc xs' cap ba' T with
          | false => false
          | true => match checkXsAgainst tc xs' j ba' T with
            | true => true
            | false => ownGoCheck1 tc j l dj xs' T ba' rest) = true at hok
      cases hsame : Nat.beq ba' ba <;> simp only [hsame] at hok
      · cases hok1 : checkXsAgainst tc xs' cap ba' T <;> simp only [hok1] at hok
        · cases hok
        · cases hstop : checkXsAgainst tc xs' j ba' T <;> simp only [hstop] at hok
          · intro q hq p' hp'
            rw [hown_eq] at hq
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact hcheck_le cap br' ba' hcap_le hbr'_le_ba' hok1 p' hp'
            · exact ih br' ba' hrest hbr'_le_ba' hok q hq' p' hp'
          · intro q hq p' hp'
            have ⟨hxQ, ha_i⟩ := hxs p' hp'
            have hT := Nat.ble_eq.mp (List.all_eq_true.mp hstop p' hp')
            rw [hown_eq] at hq
            have ⟨hy_le, hb_le⟩ : q.1 ≤ ba' ∧ q.2 ≤ j := by
              rcases List.mem_cons.mp hq with rfl | hq'
              · exact ⟨hbr'_le_ba', hcap_le⟩
              · exact ⟨Nat.le_trans (ownGo_le_best tc 1 j l dj br' rest q hq') hbr'_le_ba',
                       ownGo_cap_mem tc 1 j l dj br' rest j hrest q hq'⟩
            rw [← liftMass_eq hpow (Nat.le_trans hb_le hj_le), ← liftMass_eq hpow (Nat.le_trans ha_i hi_le)]
            exact Nat.le_trans (Nat.mul_le_mul (liftMass_n_mono hpow hxQ hb_le hj_le)
              (liftMass_x_mono hpow (Nat.le_trans ha_i hi_le) hy_le)) hT
      · cases hok
    · intro q hq p' hp'
      rw [hown_eq] at hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hcheck_le cap br' ba hcap_le (Nat.le_trans hbr'_le_br hle) hskip p' hp'
      · exact ih br' ba hrest (Nat.le_trans hbr'_le_br hle) hok q hq' p' hp'

/-- Check `stepVal tc need m i ≤ T` lazily (skipping unnecessary `ptsTab0`/`ptsTab1` evaluations). -/
def stepCheckUpper (tc : TwoContext) (need : Tab Nat) (m T i : Nat) : Bool :=
  bindN i fun i =>
  bindN (Nat.sub m i) fun j =>
  bindN (need.get (Nat.sub tc.q j)) fun k =>
  bindN (need.get (Nat.sub tc.q i)) fun l =>
  let di := tc.pow1020.get i
  let dj := tc.pow1020.get j
  let s0 := match Nat.ble k 1024 with
    | true => getChunkAux tc.L tc.laneMask 7 (tc.strongChunk0.get i) k
    | false => 0
  let s1 := match Nat.ble l 1024 with
    | true => getChunkAux tc.L tc.laneMask 7 (tc.strongChunk1.get j) l
    | false => 0
  bindN (fdivCeil (Nat.mul Q192 s0) di) fun u =>
  bindN (fdivCeil (Nat.mul Q192 s1) dj) fun v =>
  match Nat.ble u Q192 && Nat.ble v Q192 with
  | false => false
  | true =>
    let mu := liftMass tc u j
    let mvi := liftMass tc v i
    bindN mu fun mu =>
    bindN mvi fun mvi =>
    match Nat.ble (Nat.mul mu mvi) T with
    | true => true
    | false =>
      let xs' := ownGoUpper0 tc i j k di v mvi T u mu (twosideBands i)
      match xs' with
      | [] => true
      | _ => ownGoCheck1 tc j l dj xs' T v (twosideBands j)

private theorem stepCheckUpper_sound {hi : Nat} {tc : TwoContext} (hpow : PowOk hi tc)
    {need : Tab Nat} {m T i : Nat} (hi_le : i ≤ hi) (hj_le : m - i ≤ hi)
    (hok : stepCheckUpper tc need m T i = true) :
    stepVal tc need m i ≤ T ∧
    (divCeil (Q192 * (match Nat.ble (need.get (Nat.sub tc.q (Nat.sub m i))) 1024 with
      | true => getChunkAux tc.L tc.laneMask 7 (tc.strongChunk0.get i) (need.get (Nat.sub tc.q (Nat.sub m i)))
      | false => 0)) (tc.pow1020.get i) ≤ Q192 ∧
     divCeil (Q192 * (match Nat.ble (need.get (Nat.sub tc.q i)) 1024 with
      | true => getChunkAux tc.L tc.laneMask 7 (tc.strongChunk1.get (Nat.sub m i)) (need.get (Nat.sub tc.q i))
      | false => 0)) (tc.pow1020.get (Nat.sub m i)) ≤ Q192) := by
  unfold stepCheckUpper at hok
  simp only [bindN_eq, fdivCeil_eq] at hok
  set j := Nat.sub m i
  set k := need.get (Nat.sub tc.q j)
  set l := need.get (Nat.sub tc.q i)
  set di := tc.pow1020.get i
  set dj := tc.pow1020.get j
  set u := divCeil (Q192 * (match Nat.ble k 1024 with | true => getChunkAux tc.L tc.laneMask 7 (tc.strongChunk0.get i) k | false => 0)) di
  set v := divCeil (Q192 * (match Nat.ble l 1024 with | true => getChunkAux tc.L tc.laneMask 7 (tc.strongChunk1.get j) l | false => 0)) dj
  change (match Nat.ble u Q192 && Nat.ble v Q192 with | false => false | true => match Nat.ble (Nat.mul (liftMass tc u j) (liftMass tc v i)) T with | true => true | false => match ownGoUpper0 tc i j k di v (liftMass tc v i) T u (liftMass tc u j) (twosideBands i) with | [] => true | _ => ownGoCheck1 tc j l dj (ownGoUpper0 tc i j k di v (liftMass tc v i) T u (liftMass tc u j) (twosideBands i)) T v (twosideBands j)) = true at hok
  cases huv : Nat.ble u Q192 && Nat.ble v Q192 <;> simp only [huv] at hok
  · cases hok
  · have ⟨huQ, hvQ⟩ : u ≤ Q192 ∧ v ≤ Q192 := by
      have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp huv
      exact ⟨Nat.ble_eq.mp h1, Nat.ble_eq.mp h2⟩
    refine ⟨?_, huQ, hvQ⟩
    cases htop : Nat.ble (Nat.mul (liftMass tc u j) (liftMass tc v i)) T <;> simp only [htop] at hok
    · set xs' := ownGoUpper0 tc i j k di v (liftMass tc v i) T u (liftMass tc u j) (twosideBands i)
      have ⟨hxs_ok, hxs_cov⟩ := ownGoUpper0_sound (k := k) (di := di) (T := T) hpow hi_le hj_le hvQ (twosideBands i) u u
        (twosideBands_cap_le i) (Nat.le_refl u) huQ
      unfold stepVal
      rw [pairMax_le_iff]
      intro p hp q hq
      have hy_le : q.1 ≤ v := ownGo_le_best tc 1 j l dj v (twosideBands j) q hq
      have hb_le : q.2 ≤ j := ownGo_cap_mem tc 1 j l dj v (twosideBands j) j (twosideBands_cap_le j) q hq
      rcases hxs_cov p hp q.1 q.2 hy_le hb_le with hleT | ⟨p', hp', hpx, hpa⟩
      · exact hleT
      · change p' ∈ xs' at hp'
        cases hxs_nil : xs' with
        | nil => rw [hxs_nil] at hp'; cases hp'
        | cons x0 xr =>
          rw [hxs_nil] at hok hp'
          have hchk := ownGoCheck1_sound hpow hi_le hj_le (by rw [← hxs_nil]; exact hxs_ok)
            (twosideBands j) v v (twosideBands_cap_le j) (Nat.le_refl v) hok q hq p' hp'
          rw [hpa]
          have hle_b := liftMass_x_mono hpow (Nat.le_trans hb_le hj_le) hpx
          rw [liftMass_eq hpow (Nat.le_trans hb_le hj_le), liftMass_eq hpow (Nat.le_trans hb_le hj_le)] at hle_b
          exact Nat.le_trans (Nat.mul_le_mul_right _ hle_b) hchk
    · have hT : liftMass tc u j * liftMass tc v i ≤ T := Nat.ble_eq.mp htop
      rw [liftMass_eq hpow (show j ≤ hi from hj_le), liftMass_eq hpow hi_le] at hT
      exact Nat.le_trans (stepVal_le_top hpow hi_le hj_le huQ hvQ) hT

/-- Check `L < stepVal tc need m i` (with early exit on first exceeding pair!). -/
def stepExceeds (tc : TwoContext) (need : Tab Nat) (m L i : Nat) : Bool :=
  bindN i fun i =>
  bindN (Nat.sub m i) fun j =>
  bindN (need.get (Nat.sub tc.q j)) fun k =>
  bindN (need.get (Nat.sub tc.q i)) fun l =>
  let di := tc.pow1020.get i
  let dj := tc.pow1020.get j
  let s0 := match Nat.ble k 1024 with
    | true => getChunkAux tc.L tc.laneMask 7 (tc.strongChunk0.get i) k
    | false => 0
  let s1 := match Nat.ble l 1024 with
    | true => getChunkAux tc.L tc.laneMask 7 (tc.strongChunk1.get j) l
    | false => 0
  bindN (fdivCeil (Nat.mul Q192 s0) di) fun u =>
  bindN (fdivCeil (Nat.mul Q192 s1) dj) fun v =>
  match Nat.ble (Nat.mul (liftMass tc u j) (liftMass tc v i)) L with
  | true => false
  | false =>
    let xs := tc.ownGo 0 i k di u (twosideBands i)
    let ys := tc.ownGo 1 j l dj v (twosideBands j)
    xs.any fun (x, a) =>
      ys.any fun (y, b) => Nat.blt L (Nat.mul (liftMass tc x b) (liftMass tc y a))

private theorem stepExceeds_sound {hi : Nat} {tc : TwoContext} (hpow : PowOk hi tc)
    {need : Tab Nat} {m L i : Nat} (hi_le : i ≤ hi) (hj_le : m - i ≤ hi)
    (h : stepExceeds tc need m L i = true) : L < stepVal tc need m i := by
  unfold stepExceeds at h
  simp only [bindN_eq, fdivCeil_eq] at h
  set j := Nat.sub m i
  set k := need.get (Nat.sub tc.q j)
  set l := need.get (Nat.sub tc.q i)
  set di := tc.pow1020.get i
  set dj := tc.pow1020.get j
  set u := divCeil (Q192 * (match Nat.ble k 1024 with | true => getChunkAux tc.L tc.laneMask 7 (tc.strongChunk0.get i) k | false => 0)) di
  set v := divCeil (Q192 * (match Nat.ble l 1024 with | true => getChunkAux tc.L tc.laneMask 7 (tc.strongChunk1.get j) l | false => 0)) dj
  change (match Nat.ble (liftMass tc u j * liftMass tc v i) L with
    | true => false
    | false => (tc.ownGo 0 i k di u (twosideBands i)).any fun (x, a) =>
        (tc.ownGo 1 j l dj v (twosideBands j)).any fun (y, b) => Nat.blt L (Nat.mul (liftMass tc x b) (liftMass tc y a))) = true at h
  cases hskip : Nat.ble (liftMass tc u j * liftMass tc v i) L <;> simp only [hskip] at h
  · rw [List.any_eq_true] at h
    obtain ⟨⟨x, a⟩, hxa, hys⟩ := h
    rw [List.any_eq_true] at hys
    obtain ⟨⟨y, b⟩, hyb, hgt⟩ := hys
    have ha := ownGo_cap_mem tc 0 i k di u (twosideBands i) i (twosideBands_cap_le i) (x, a) hxa
    have hb := ownGo_cap_mem tc 1 j l dj v (twosideBands j) j (twosideBands_cap_le j) (y, b) hyb
    have hlt : L < tc.boost x b * tc.boost y a := by
      have h1 := Nat.blt_eq.mp hgt
      change L < liftMass tc x b * liftMass tc y a at h1
      rw [liftMass_eq hpow (Nat.le_trans hb hj_le), liftMass_eq hpow (Nat.le_trans ha hi_le)] at h1
      exact h1
    by_contra hle
    have hle' : pairMax tc (tc.ownGo 0 i k di u (twosideBands i)) (tc.ownGo 1 j l dj v (twosideBands j)) 0 ≤ L := by
      change stepVal tc need m i ≤ L; omega
    have hpm := (pairMax_le_iff tc _ _ L).mp hle' (x, a) hxa (y, b) hyb
    dsimp only at hpm
    omega
  · cases h

/-- For `found = false`: computes exact value `v` (pruned by `L`) to detect witness `L < v ≤ T`,
    then switches to fast lazy `stepCheckUpper` for all remaining `i`! -/
def goSide (tc : TwoContext) (need : Tab Nat) (m L T : Nat) : Bool → List Nat → Bool
  | found, [] => found
  | true, i :: rest =>
    stepCheckUpper tc need m T i && goSide tc need m L T true rest
  | false, i :: rest =>
    bindN i fun i =>
    bindN (Nat.sub m i) fun j =>
    bindN (need.get (Nat.sub tc.q j)) fun k =>
    bindN (need.get (Nat.sub tc.q i)) fun l =>
    let di := tc.pow1020.get i
    let dj := tc.pow1020.get j
    let s0 := match Nat.ble k 1024 with
      | true => getChunkAux tc.L tc.laneMask 7 (tc.strongChunk0.get i) k
      | false => 0
    let s1 := match Nat.ble l 1024 with
      | true => getChunkAux tc.L tc.laneMask 7 (tc.strongChunk1.get j) l
      | false => 0
    bindN (fdivCeil (Nat.mul Q192 s0) di) fun u =>
    bindN (fdivCeil (Nat.mul Q192 s1) dj) fun v =>
    match Nat.ble u Q192 && Nat.ble v Q192 with
    | false => false
    | true =>
      match Nat.ble (Nat.mul (liftMass tc u j) (liftMass tc v i)) L with
      | true => goSide tc need m L T false rest
      | false =>
        let xs := tc.ownGo 0 i k di u (twosideBands i)
        let ys := tc.ownGo 1 j l dj v (twosideBands j)
        let best := xs.foldl (fun z (x, a) =>
          ys.foldl (fun z (y, b) =>
            increase z (Nat.mul (liftMass tc x b) (liftMass tc y a))) z) L
        bindN best fun best =>
        match Nat.ble best L with
        | true => goSide tc need m L T false rest
        | false =>
          match Nat.ble best T with
          | true => goSide tc need m L T true rest
          | false => false

private theorem goSide_sound {hi : Nat} {tc : TwoContext} (hpow : PowOk hi tc)
    {need : Tab Nat} {m L T : Nat} (hm : m ≤ hi) (hLT : L ≤ T) :
    ∀ (found : Bool) (ls : List Nat), (∀ i ∈ ls, i ≤ m) →
      goSide tc need m L T found ls = true →
      (∀ i ∈ ls, stepVal tc need m i ≤ T ∧
        divCeil (Q192 * (match Nat.ble (need.get (Nat.sub tc.q (Nat.sub m i))) 1024 with
          | true => getChunkAux tc.L tc.laneMask 7 (tc.strongChunk0.get i) (need.get (Nat.sub tc.q (Nat.sub m i)))
          | false => 0)) (tc.pow1020.get i) ≤ Q192 ∧
        divCeil (Q192 * (match Nat.ble (need.get (Nat.sub tc.q i)) 1024 with
          | true => getChunkAux tc.L tc.laneMask 7 (tc.strongChunk1.get (Nat.sub m i)) (need.get (Nat.sub tc.q i))
          | false => 0)) (tc.pow1020.get (Nat.sub m i)) ≤ Q192) ∧
      (found = false → ∃ i ∈ ls, L < stepVal tc need m i) := by
  intro found ls
  induction ls generalizing found with
  | nil =>
    intro _ h; cases found
    · cases h
    · exact ⟨fun _ hx => (by cases hx), fun hf => (by cases hf)⟩
  | cons i rest ih =>
    intro hmem h
    have hi_m : i ≤ m := hmem i (by simp)
    have hi_le : i ≤ hi := by omega
    have hj_le : m - i ≤ hi := by omega
    have hrest : ∀ x ∈ rest, x ≤ m := fun x hx => hmem x (List.mem_cons_of_mem _ hx)
    cases found
    · unfold goSide at h
      simp only [bindN_eq, fdivCeil_eq] at h
      set j := Nat.sub m i
      set k := need.get (Nat.sub tc.q j)
      set l := need.get (Nat.sub tc.q i)
      set di := tc.pow1020.get i
      set dj := tc.pow1020.get j
      set u := divCeil (Q192 * (match Nat.ble k 1024 with | true => getChunkAux tc.L tc.laneMask 7 (tc.strongChunk0.get i) k | false => 0)) di
      set v := divCeil (Q192 * (match Nat.ble l 1024 with | true => getChunkAux tc.L tc.laneMask 7 (tc.strongChunk1.get j) l | false => 0)) dj
      change (match Nat.ble u Q192 && Nat.ble v Q192 with
        | false => false
        | true => match Nat.ble (liftMass tc u j * liftMass tc v i) L with
          | true => goSide tc need m L T false rest
          | false =>
            let best := (tc.ownGo 0 i k di u (twosideBands i)).foldl (fun z (x, a) =>
              (tc.ownGo 1 j l dj v (twosideBands j)).foldl (fun z (y, b) =>
                increase z (liftMass tc x b * liftMass tc y a)) z) L
            match Nat.ble best L with
            | true => goSide tc need m L T false rest
            | false => match Nat.ble best T with | true => goSide tc need m L T true rest | false => false) = true at h
      cases huv : Nat.ble u Q192 && Nat.ble v Q192 <;> simp only [huv] at h
      · cases h
      · have ⟨huQ, hvQ⟩ : u ≤ Q192 ∧ v ≤ Q192 := by
          have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp huv
          exact ⟨Nat.ble_eq.mp h1, Nat.ble_eq.mp h2⟩
        cases hskip : Nat.ble (liftMass tc u j * liftMass tc v i) L <;> simp only [hskip] at h
        · have hfold_eq :
              (tc.ownGo 0 i k di u (twosideBands i)).foldl (fun z (x, a) =>
                (tc.ownGo 1 j l dj v (twosideBands j)).foldl (fun z (y, b) =>
                  increase z (liftMass tc x b * liftMass tc y a)) z) L =
              max L (stepVal tc need m i) := by
            have hconv : ∀ (ls' rs' : List (Nat × Nat)) (z0 : Nat),
                (∀ p ∈ ls', p.2 ≤ i) → (∀ q ∈ rs', q.2 ≤ j) →
                ls'.foldl (fun z (x, a) => rs'.foldl (fun z (y, b) => increase z (liftMass tc x b * liftMass tc y a)) z) z0 =
                pairMax tc ls' rs' z0 := by
              intro ls' rs'; induction ls' with
              | nil => intro _ _ _; rfl
              | cons p ps ihl =>
                obtain ⟨x, a⟩ := p; intro z0 hls' hrs'
                have ha_le : a ≤ hi := Nat.le_trans (hls' (x, a) (by simp)) hi_le
                simp only [List.foldl_cons, pairMax]
                have hin : ∀ (rs'' : List (Nat × Nat)) (z' : Nat), (∀ q ∈ rs'', q.2 ≤ j) →
                    rs''.foldl (fun z (y, b) => increase z (liftMass tc x b * liftMass tc y a)) z' =
                    rs''.foldl (fun z (y, b) => max z (tc.boost x b * tc.boost y a)) z' := by
                  intro rs''; induction rs'' with
                  | nil => intro _ _; rfl
                  | cons q' qs' ihr =>
                    obtain ⟨y, b⟩ := q'; intro z' hrs''
                    have hb_le : b ≤ hi := Nat.le_trans (hrs'' (y, b) (by simp)) hj_le
                    rw [List.foldl_cons, List.foldl_cons]
                    dsimp only
                    rw [increase_eq, liftMass_eq hpow hb_le, liftMass_eq hpow ha_le]
                    exact ihr _ (fun r hr => hrs'' r (List.mem_cons_of_mem _ hr))
                rw [hin rs' z0 hrs']
                exact ihl _ (fun r hr => hls' r (List.mem_cons_of_mem _ hr)) hrs'
            rw [hconv _ _ L (ownGo_cap_mem tc 0 i k di u _ i (twosideBands_cap_le i))
                (ownGo_cap_mem tc 1 j l dj v _ j (twosideBands_cap_le j)), pairMax_init]
            rfl
          rw [hfold_eq] at h
          cases hbl : Nat.ble (max L (stepVal tc need m i)) L <;> simp only [hbl] at h
          · cases hbt : Nat.ble (max L (stepVal tc need m i)) T <;> simp only [hbt] at h
            · cases h
            · have hgt : L < stepVal tc need m i := by
                have : ¬ max L (stepVal tc need m i) ≤ L := by
                  intro h0; have := Nat.ble_eq.mpr h0; rw [hbl] at this; cases this
                omega
              have hle : stepVal tc need m i ≤ T := by
                have := Nat.ble_eq.mp hbt; omega
              have ⟨hall, _⟩ := ih true hrest h
              refine ⟨fun x hx => ?_, fun _ => ⟨i, by simp, hgt⟩⟩
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact ⟨hle, huQ, hvQ⟩
              · exact hall x hx'
          · have hleL : stepVal tc need m i ≤ L := by have := Nat.ble_eq.mp hbl; omega
            have ⟨hall, hex⟩ := ih false hrest h
            refine ⟨fun x hx => ?_, fun _ => ?_⟩
            · rcases List.mem_cons.mp hx with rfl | hx'
              · exact ⟨by omega, huQ, hvQ⟩
              · exact hall x hx'
            · obtain ⟨w, hw, hgt⟩ := hex rfl
              exact ⟨w, List.mem_cons_of_mem _ hw, hgt⟩
        · have hL := Nat.ble_eq.mp hskip
          have hL' : tc.boost u j * tc.boost v i ≤ L := by
            rw [← liftMass_eq hpow (show j ≤ hi from hj_le), ← liftMass_eq hpow hi_le]; exact hL
          have hleL : stepVal tc need m i ≤ L := Nat.le_trans (stepVal_le_top hpow hi_le hj_le huQ hvQ) hL'
          have ⟨hall, hex⟩ := ih false hrest h
          refine ⟨fun x hx => ?_, fun _ => ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx'
            · exact ⟨by omega, huQ, hvQ⟩
            · exact hall x hx'
          · obtain ⟨w, hw, hgt⟩ := hex rfl
            exact ⟨w, List.mem_cons_of_mem _ hw, hgt⟩
    · unfold goSide at h
      obtain ⟨hhead, htail⟩ := Bool.and_eq_true_iff.mp h
      have h1 := stepCheckUpper_sound hpow hi_le hj_le hhead
      have ⟨hall, _⟩ := ih true hrest htail
      refine ⟨fun x hx => ?_, fun hf => by cases hf⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h1
      · exact hall x hx'

def checkJoint (tc : TwoContext) (e m z2 exp : Nat) : Bool :=
  match Nat.ble exp z2 with
  | false => false
  | true =>
    let need := tc.need128.get (Nat.sub 28 e)
    let T := Nat.mul Q192 exp
    let L := match Nat.beq exp 0 with
      | true => 0
      | false => Nat.mul Q192 (Nat.sub exp 1)
    bindN T fun T => bindN L fun L =>
    match Nat.beq exp z2 with
    | true =>
      match Nat.beq exp 0 with
      | true => true
      | false =>
        -- We also verify `u, v ≤ Q192` isn't needed for lower bound! Wait: `twosideStep_eq_stepVal`
        -- needs `u, v ≤ Q192` for the `cap ≤ z` skip? NO: `twosideStep` ONLY uses `stepVal ≤ boost u j * boost v i`
        -- when `boost u j * boost v i ≤ z`, which can ONLY happen if `z` ALREADY exceeded `L`?
        -- WAIT: for soundness of `exp == z2`, we only need `L < z_actual`!
        -- In `twosideMinFast`, `z_actual ≥ L + 1` whenever `∃ i, L < stepVal i` AND no prior step skipped falsely!
        -- Wait: `stepVal` IS ALWAYS `≤ tc.boost u j * tc.boost v i` when `u, v ≤ Q192`.
        -- Wait: we only need `stepVal ≤ tc.boost u j * tc.boost v i` at the witness `i` itself!
        -- If `L < stepVal i`, and at step `i` in `foldl`, either `z_before > L` ALREADY (done!),
        -- or `z_before ≤ L < stepVal i ≤ tc.boost u j * tc.boost v i` (so `z_before` does NOT skip `i`!).
        -- Checking `u ≤ Q192 && v ≤ Q192` inside `stepExceeds`? Actually if `boost u j * boost v i ≤ L`,
        -- `stepExceeds` ALREADY returns `false`! So if `stepExceeds` returns `true`, we ALREADY know
        -- `L < liftMass u j * liftMass v i = tc.boost u j * tc.boost v i`! So `z_before ≤ L` NEVER skips `i`!!
        (peakOrder m).any (stepExceeds tc need m L)
    | false =>
      goSide tc need m L T (Nat.beq exp 0) (peakOrder m)

private theorem peakOrder_le (m : Nat) : ∀ i ∈ peakOrder m, i ≤ m :=
  fun i hi => Nat.lt_succ_iff.mp (List.mem_range.mp ((mem_peakOrder_iff m i).mp hi))

private theorem twosideStep_ge_z (tc : TwoContext) (need : Tab Nat) (m cap z i : Nat) :
    z ≤ tc.twosideStep need m cap z i := by
  unfold TwoContext.twosideStep; rw [bindN_eq]
  cases Nat.ble cap z <;> dsimp only
  · rw [bindN_eq, bindN_eq]
    cases Nat.ble _ z <;> dsimp only
    · have hge : ∀ (ls rs : List (Nat × Nat)) (z0 : Nat),
          z0 ≤ ls.foldl (fun z1 (x, a) => bindN z1 fun z1 => rs.foldl (fun z2' (y, b) =>
            bindN z2' fun z2' => fmax z2' (Nat.mul (tc.boost x b) (tc.boost y a))) z1) z0 := by
        intro ls rs; induction ls with
        | nil => intro _; exact Nat.le_refl _
        | cons p ps ihl =>
          obtain ⟨x, a⟩ := p; intro z0; simp only [List.foldl_cons, bindN_eq]
          have hin : ∀ (rs' : List (Nat × Nat)) (z' : Nat),
              z' ≤ rs'.foldl (fun z2' (y, b) => bindN z2' fun z2' => fmax z2' (Nat.mul (tc.boost x b) (tc.boost y a))) z' := by
            intro rs'; induction rs' with
            | nil => intro _; exact Nat.le_refl _
            | cons q' qs' ihr =>
              obtain ⟨y, b⟩ := q'; intro z'
              rw [List.foldl_cons]; dsimp only; rw [bindN_eq, fmax_eq]
              exact Nat.le_trans (Nat.le_max_left _ _) (ihr _)
          exact Nat.le_trans (hin rs z0) (ihl _)
      exact hge _ _ z
    · exact Nat.le_refl _
  · exact Nat.le_refl _

private theorem foldl_twosideStep_mono_z (tc : TwoContext) (need : Tab Nat) (m cap : Nat) :
    ∀ (ls : List Nat) (z : Nat), z ≤ ls.foldl (tc.twosideStep need m cap) z := by
  intro ls; induction ls with
  | nil => intro _; exact Nat.le_refl _
  | cons a rest ih =>
    intro z; simp only [List.foldl_cons]
    exact Nat.le_trans (twosideStep_ge_z tc need m cap z a) (ih _)

private theorem foldl_twosideStep_gt_of_exceeds {hi : Nat} {tc : TwoContext} (hpow : PowOk hi tc)
    {need : Tab Nat} {m cap L : Nat} (hm : m ≤ hi) (hL_lt_cap : L < cap) :
    ∀ (ls : List Nat) (z : Nat), (∀ i ∈ ls, i ≤ m) →
      (∃ i ∈ ls, stepExceeds tc need m L i = true) →
      L < ls.foldl (tc.twosideStep need m cap) z := by
  intro ls; induction ls with
  | nil => rintro _ _ ⟨_, h, _⟩; cases h
  | cons i rest ih =>
    intro z hmem ⟨w, hw, hex⟩
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hw with hwi | hw'
    · subst hwi
      by_cases hzl : L < z
      · exact Nat.lt_of_lt_of_le hzl (foldl_twosideStep_mono_z tc need m cap (w :: rest) z)
      · have hi_m : w ≤ m := hmem w (by simp)
        have hi_le : w ≤ hi := by omega
        have hj_le : m - w ≤ hi := by omega
        have hsv : L < stepVal tc need m w := stepExceeds_sound hpow hi_le hj_le hex
        have htop_gt : L < tc.boost (divCeil (Q192 * (match Nat.ble (need.get (Nat.sub tc.q (Nat.sub m w))) 1024 with
              | true => getChunkAux tc.L tc.laneMask 7 (tc.strongChunk0.get w) (need.get (Nat.sub tc.q (Nat.sub m w)))
              | false => 0)) (tc.pow1020.get w)) (Nat.sub m w) *
            tc.boost (divCeil (Q192 * (match Nat.ble (need.get (Nat.sub tc.q w)) 1024 with
              | true => getChunkAux tc.L tc.laneMask 7 (tc.strongChunk1.get (Nat.sub m w)) (need.get (Nat.sub tc.q w))
              | false => 0)) (tc.pow1020.get (Nat.sub m w))) w := by
          unfold stepExceeds at hex; simp only [bindN_eq, fdivCeil_eq] at hex
          set jw := Nat.sub m w
          set kw := need.get (Nat.sub tc.q jw)
          set lw := need.get (Nat.sub tc.q w)
          set uw := divCeil (Q192 * (match Nat.ble kw 1024 with | true => getChunkAux tc.L tc.laneMask 7 (tc.strongChunk0.get w) kw | false => 0)) (tc.pow1020.get w)
          set vw := divCeil (Q192 * (match Nat.ble lw 1024 with | true => getChunkAux tc.L tc.laneMask 7 (tc.strongChunk1.get jw) lw | false => 0)) (tc.pow1020.get jw)
          change (match Nat.ble (liftMass tc uw jw * liftMass tc vw w) L with | true => false | false => _) = true at hex
          cases hsk : Nat.ble (liftMass tc uw jw * liftMass tc vw w) L <;> simp only [hsk] at hex
          · have hnot : ¬ liftMass tc uw jw * liftMass tc vw w ≤ L := by
              intro h0; have := Nat.ble_eq.mpr h0; rw [hsk] at this; cases this
            rw [liftMass_eq hpow (show jw ≤ hi from hj_le), liftMass_eq hpow hi_le] at hnot
            omega
          · cases hex
        have hstep_gt : L < tc.twosideStep need m cap z w := by
          unfold TwoContext.twosideStep; rw [bindN_eq]
          have hnc : Nat.ble cap z = false := by
            apply Bool.eq_false_iff.mpr; intro h0; have := Nat.ble_eq.mp h0; omega
          rw [hnc]; dsimp only; simp only [bindN_eq, fdivCeil_eq]
          split
          · rename_i hle_top
            exfalso
            have hle : tc.boost (divCeil (Q192 * (match Nat.ble (need.get (Nat.sub tc.q (Nat.sub m w))) 1024 with
                | true => getChunkAux tc.L tc.laneMask 7 (tc.strongChunk0.get w) (need.get (Nat.sub tc.q (Nat.sub m w)))
                | false => 0)) (tc.pow1020.get w)) (Nat.sub m w) *
              tc.boost (divCeil (Q192 * (match Nat.ble (need.get (Nat.sub tc.q w)) 1024 with
                | true => getChunkAux tc.L tc.laneMask 7 (tc.strongChunk1.get (Nat.sub m w)) (need.get (Nat.sub tc.q w))
                | false => 0)) (tc.pow1020.get (Nat.sub m w))) w ≤ z := Nat.ble_eq.mp hle_top
            omega
          · have hfold : ∀ (ls' rs' : List (Nat × Nat)) (z0 : Nat),
                ls'.foldl (fun z1 (x, a) => rs'.foldl (fun z2' (y, b) =>
                  fmax z2' (Nat.mul (tc.boost x b) (tc.boost y a))) z1) z0 =
                pairMax tc ls' rs' z0 := by
              intro ls' rs'; induction ls' with
              | nil => intro _; rfl
              | cons p ps ihl =>
                obtain ⟨x, a⟩ := p; intro z0; simp only [List.foldl_cons, pairMax]
                have hin : ∀ (rs'' : List (Nat × Nat)) (z' : Nat),
                    rs''.foldl (fun z2' (y, b) => fmax z2' (Nat.mul (tc.boost x b) (tc.boost y a))) z' =
                    rs''.foldl (fun z2' (y, b) => max z2' (tc.boost x b * tc.boost y a)) z' := by
                  intro rs'' z'
                  congr 1; funext z2' p'; obtain ⟨y, b⟩ := p'; exact fmax_eq _ _
                rw [hin rs' z0]; exact ihl _
            rw [hfold, pairMax_init]
            change L < max z (stepVal tc need m w)
            omega
        exact Nat.lt_of_lt_of_le hstep_gt (foldl_twosideStep_mono_z tc need m cap rest _)
    · exact ih _ (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) ⟨w, hw', hex⟩

theorem checkJoint_sound {hi : Nat} {tc : TwoContext} (hpow : PowOk hi tc)
    {e m z2 exp : Nat} (hm : m ≤ hi) (h : checkJoint tc e m z2 exp = true) :
    tc.twosideMinFast e m z2 = exp := by
  have hQ : 0 < Q192 := by decide
  unfold checkJoint at h
  cases hez : Nat.ble exp z2 <;> simp only [hez] at h
  · cases h
  · have hexp_le : exp ≤ z2 := Nat.ble_eq.mp hez
    simp only [bindN_eq] at h
    unfold TwoContext.twosideMinFast
    simp only [bindN_eq, fmin_eq, fdivCeil_eq]
    set need := tc.need128.get (Nat.sub 28 e)
    set cap := Nat.mul Q192 z2
    set T := Nat.mul Q192 exp
    set L := match Nat.beq exp 0 with | true => 0 | false => Nat.mul Q192 (Nat.sub exp 1)
    cases heqz : Nat.beq exp z2 <;> simp only [heqz] at h
    · -- exp < z2
      have hlt_z2 : exp < z2 := by
        have hne : exp ≠ z2 := fun h0 => by rw [h0, Nat.beq_refl] at heqz; cases heqz
        omega
      have hLT : L ≤ T := by
        cases he0 : Nat.beq exp 0 <;> simp only [L, T, he0]
        · exact Nat.mul_le_mul_left Q192 (Nat.sub_le exp 1)
        · exact Nat.zero_le _
      have ⟨hall, hex⟩ := goSide_sound hpow hm hLT (Nat.beq exp 0) (peakOrder m) (peakOrder_le m) h
      have hfold_eq : ∀ (ls : List Nat) (z : Nat),
          (∀ i ∈ ls, i ≤ m ∧
            divCeil (Q192 * (match Nat.ble (need.get (Nat.sub tc.q (Nat.sub m i))) 1024 with
              | true => getChunkAux tc.L tc.laneMask 7 (tc.strongChunk0.get i) (need.get (Nat.sub tc.q (Nat.sub m i)))
              | false => 0)) (tc.pow1020.get i) ≤ Q192 ∧
            divCeil (Q192 * (match Nat.ble (need.get (Nat.sub tc.q i)) 1024 with
              | true => getChunkAux tc.L tc.laneMask 7 (tc.strongChunk1.get (Nat.sub m i)) (need.get (Nat.sub tc.q i))
              | false => 0)) (tc.pow1020.get (Nat.sub m i)) ≤ Q192) →
          ls.foldl (tc.twosideStep need m cap) z =
          ls.foldl (fun z i => if cap ≤ z then z else max z (stepVal tc need m i)) z := by
        intro ls; induction ls with
        | nil => intro _ _; rfl
        | cons i rest ih =>
          intro z hls
          have ⟨hi_m, huQ, hvQ⟩ := hls i (by simp)
          simp only [List.foldl_cons]
          rw [twosideStep_eq_stepVal hpow (by omega : i ≤ hi) (by omega : m - i ≤ hi) huQ hvQ]
          exact ih _ (fun x hx => hls x (List.mem_cons_of_mem _ hx))
      rw [hfold_eq (peakOrder m) 0 (fun i hi' => ⟨peakOrder_le m i hi', (hall i hi').2⟩)]
      have ⟨h1, h2⟩ := foldl_max_stop (stepVal tc need m) cap (peakOrder m) 0
      set r := (peakOrder m).foldl (fun w i => if cap ≤ w then w else max w (stepVal tc need m i)) 0
      set B := (peakOrder m).foldl (fun w i => max w (stepVal tc need m i)) 0
      have hB_le_T : B ≤ T := (foldl_max_le_iff' _ T _).mpr (fun i hi' => (hall i hi').1)
      have hT_lt_cap : T < cap := Nat.mul_lt_mul_of_pos_left hlt_z2 hQ
      have hr_eq_B : r = B := h1 (by omega)
      rw [hr_eq_B]
      have hdiv_le : divCeil B Q192 ≤ exp := by
        rw [divCeil_le_iff' hQ, Nat.mul_comm]; exact hB_le_T
      cases he0 : Nat.beq exp 0
      · have hne : exp ≠ 0 := fun h0 => by rw [h0] at he0; cases he0
        obtain ⟨i, hi', hgt⟩ := hex he0
        have hB_gt : L < B := (foldl_max_gt_iff' _ L _).mpr ⟨i, hi', hgt⟩
        have hL_eq : L = Q192 * (exp - 1) := by simp [L, he0]
        have hdiv_ge : exp ≤ divCeil B Q192 := by
          rw [le_divCeil_iff' hQ (by omega), Nat.mul_comm]; omega
        omega
      · have hexp0 : exp = 0 := Nat.eq_of_beq_eq_true he0
        subst hexp0; omega
    · -- exp == z2
      have h_eq : exp = z2 := Nat.eq_of_beq_eq_true heqz
      subst h_eq
      cases he0 : Nat.beq exp 0 <;> simp only [he0] at h
      · have hne : exp ≠ 0 := fun h0 => by rw [h0] at he0; cases he0
        have hL_eq : L = Q192 * (exp - 1) := by simp [L, he0]
        have hL_lt_cap : L < cap := by
          rw [hL_eq]; exact Nat.mul_lt_mul_of_pos_left (by omega) hQ
        rw [List.any_eq_true] at h
        have hgt := foldl_twosideStep_gt_of_exceeds hpow hm hL_lt_cap (peakOrder m) 0 (peakOrder_le m) h
        have hdiv_ge : exp ≤ divCeil ((peakOrder m).foldl (tc.twosideStep need m cap) 0) Q192 := by
          rw [le_divCeil_iff' hQ (by omega), Nat.mul_comm]; omega
        exact Nat.min_eq_left hdiv_ge
      · have hexp0 : exp = 0 := Nat.eq_of_beq_eq_true he0
        subst hexp0; simp

noncomputable def checkEntry (hi : Nat) (tb : TwoContext) (late : Tab Nat) (mask : Nat) (t : Triple)
    (es : List Nat) : Bool :=
  bindN t.1 fun q =>
  let tc := tb.retarget q
  let wfChunk := splitChunk 200 4 (mkMasks 200 4) t.2.1
  let expChunk := splitChunk 200 4 (mkMasks 200 4) t.2.2
  es.all fun e => (List.range 5).all fun d =>
    bindN (Nat.add (Nat.mul 5 e) d) fun idx =>
    bindN (match Nat.blt idx 256 with
      | true => getChunkAux 200 mask 4 expChunk idx
      | false => lane 200 t.2.2 idx) fun exp =>
    bindN (fmax 2 (Nat.sub q d)) fun m =>
    let zF := getChunkAux 200 mask 4 wfChunk idx
    match Nat.blt e 28 with
    | true =>
      match Nat.ble m hi with
      | true => checkJoint tc e m (fmin zF (tc.wide384Fast e m)) exp
      | false => Nat.beq (tc.twosideMinFast e m (fmin zF (tc.wide384Fast e m))) exp
    | false => Nat.beq (fmin zF (getWideLate late mask e m true)) exp

noncomputable def test (hi : Nat) (ts : List Triple) (es : List Nat) : Bool :=
  match Nat.blt hi 128 with
  | false => AggregateGeometry.Side.strip hi ts es
  | true =>
    let tb := buildTwoBase hi
    let lc := splitChunk 200 7 (mkMasks 200 7) wideLatePack
    bindN (Nat.sub (Nat.shiftLeft 1 200) 1) fun mask =>
    ts.all fun t => checkEntry hi tb lc mask t es

theorem original {hi : Nat} {ts : List Triple} {es : List Nat} (h : test hi ts es = true) :
    AggregateGeometry.Side.strip hi ts es = true := by
  unfold test at h
  cases hhi : Nat.blt hi 128 <;> simp only [hhi] at h
  · exact h
  · have hhi128 : hi < 128 := Nat.blt_eq.mp hhi
    unfold checkEntry at h
    unfold AggregateGeometry.Side.strip AggregateGeometry.Side.actual expected
    simp only [bindN_eq, List.all_eq_true] at h ⊢
    intro t ht e he d hd
    have h1 := h t ht e he d hd
    set idx := Nat.add (Nat.mul 5 e) d
    have hexp : (match Nat.blt idx 256 with
        | true => getChunkAux 200 (Nat.sub (Nat.shiftLeft 1 200) 1) 4 (splitChunk 200 4 (mkMasks 200 4) t.2.2) idx
        | false => lane 200 t.2.2 idx) = lane 200 t.2.2 idx := by
      cases hlt : Nat.blt idx 256 with
      | false => rfl
      | true => exact getChunkAux_splitChunk 200 4 t.2.2 idx (Nat.blt_eq.mp hlt)
    rw [hexp] at h1
    cases he28 : Nat.blt e 28 <;> simp only [he28] at h1 ⊢
    · exact h1
    · cases hm : Nat.ble (fmax 2 (Nat.sub t.1 d)) hi <;> simp only [hm] at h1
      · exact h1
      · exact Nat.beq_eq.mpr (checkJoint_sound (buildTwoBase_powOk hi hhi128 t.1) (Nat.ble_eq.mp hm) h1)

theorem sub {hi : Nat} {ts : List Triple} {es ds : List Nat}
    (h : test hi ts es = true) (hsub : ∀ e ∈ ds, e ∈ es) :
    AggregateGeometry.Side.strip hi ts ds = true := by
  have hall := original h
  unfold AggregateGeometry.Side.strip at hall ⊢
  simp only [bindN_eq, List.all_eq_true] at hall ⊢
  intro t ht e he d hd
  exact hall t ht e (hsub e he) d hd

end FastGridIndexV2

namespace PackedLossV3
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.Window A156.RowsClosed.WindowGeom A156.RowsClosed.BridgeStrip
open A156.RowsClosed.WindowSound4 A156.RowsClosed.Calendar8.Fast.Pack
open ShrincsGolfCandidate.M_b380035546dec2a5 ShrincsGolfCandidate.M_8a6cd662e3d1aaf5
open AggregateCurve AggregateRatesBook AggregateDemand

/-! ## 1. Precomputed Ceiling Division Helpers -/

def Q192m1 : Nat := Nat.sub Q192 1
def Q193 : Nat := Nat.mul 2 Q192
def Q193m1 : Nat := Nat.sub Q193 1
def Q384 : Nat := Q192 ^ 2
def Q384m1 : Nat := Nat.sub Q384 1

def divQ192 (x : Nat) : Nat := Nat.div (Nat.add x Q192m1) Q192
def div2Q192 (x : Nat) : Nat := Nat.div (Nat.add x Q193m1) Q193
def divQ384 (x : Nat) : Nat := Nat.div (Nat.add x Q384m1) Q384
def div2 (x : Nat) : Nat := Nat.div (Nat.add x 1) 2

theorem div_ceil_fast (x d : Nat) (hd : 0 < d) :
    Nat.div (Nat.add x (Nat.sub d 1)) d = divCeil x d := by
  unfold divCeil; congr 1; change x + (d - 1) = x + d - 1; omega

theorem nat_shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b

theorem divQ192_eq (x : Nat) : divQ192 x = divCeil x Q192 :=
  div_ceil_fast x Q192 (Nat.two_pow_pos 192)

theorem div2Q192_eq (x : Nat) : div2Q192 x = divCeil x (2 * Q192) :=
  div_ceil_fast x Q193 (Nat.mul_pos (by omega) (Nat.two_pow_pos 192))

theorem divQ384_eq (x : Nat) : divQ384 x = divCeil x Q384 :=
  div_ceil_fast x Q384 (Nat.pow_pos (Nat.two_pow_pos 192))

theorem div2_eq (x : Nat) : div2 x = divCeil x 2 :=
  div_ceil_fast x 2 (by omega)

theorem divCeil_Q192_mul (x : Nat) : divCeil (Q192 * x) Q192 = x := by
  unfold divCeil Q192
  have hpos : 0 < 2 ^ 192 := Nat.two_pow_pos 192
  have heq : 2 ^ 192 * x + 2 ^ 192 - 1 = (2 ^ 192 - 1) + 2 ^ 192 * x := by omega
  rw [heq, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]

/-! ## 2. Sound Lower-Bound Early-Stop Book Evaluator (`term0` + `evalPtrV3` + `checkPtrV3`) -/

private theorem land_two_pow_sub_one_eq (a m n : Nat) (hmn : m ≤ n) :
    Nat.land (Nat.land a (Nat.sub (Nat.shiftLeft 1 n) 1)) (Nat.sub (Nat.shiftLeft 1 m) 1) =
    Nat.land a (Nat.sub (Nat.shiftLeft 1 m) 1) := by
  apply Nat.eq_of_testBit_eq; intro i
  have hm : Nat.sub (Nat.shiftLeft 1 m) 1 = 2 ^ m - 1 := by simp [Nat.shiftLeft_eq]
  have hn : Nat.sub (Nat.shiftLeft 1 n) 1 = 2 ^ n - 1 := by simp [Nat.shiftLeft_eq]
  rw [hm, hn]
  change ((a &&& (2 ^ n - 1)) &&& (2 ^ m - 1)).testBit i = (a &&& (2 ^ m - 1)).testBit i
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and,
      Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < m
  · have hin : i < n := by omega
    simp [hi, hin]
  · simp [hi]

private theorem shiftRight_land_two_pow_sub_one (a k m : Nat) :
    Nat.shiftRight (Nat.land a (Nat.sub (Nat.shiftLeft 1 (Nat.add m k)) 1)) k =
    Nat.land (Nat.shiftRight a k) (Nat.sub (Nat.shiftLeft 1 m) 1) := by
  apply Nat.eq_of_testBit_eq; intro i
  have hm : Nat.sub (Nat.shiftLeft 1 m) 1 = 2 ^ m - 1 := by simp [Nat.shiftLeft_eq]
  have hmk : Nat.sub (Nat.shiftLeft 1 (Nat.add m k)) 1 = 2 ^ (m + k) - 1 := by simp [Nat.shiftLeft_eq]
  rw [hm, hmk]
  change ((a &&& (2 ^ (m + k) - 1)) >>> k).testBit i = ((a >>> k) &&& (2 ^ m - 1)).testBit i
  rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
  have hlt : (k + i < m + k) ↔ (i < m) := by omega
  simp [hlt]

theorem readSeries_mask (n p : Nat) :
    readSeries n (Nat.land p (Nat.sub (Nat.shiftLeft 1 (Nat.mul 32 n)) 1)) = readSeries n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    unfold readSeries
    simp only [bindN_eq]
    have h32 : (4294967295 : Nat) = Nat.sub (Nat.shiftLeft 1 32) 1 := by decide
    have hlow : Nat.land (Nat.land p (Nat.sub (Nat.shiftLeft 1 (Nat.mul 32 (n + 1))) 1)) 4294967295 =
        Nat.land p 4294967295 := by
      rw [h32]
      exact land_two_pow_sub_one_eq p 32 (Nat.mul 32 (n + 1)) (by change 32 ≤ 32 * (n + 1); omega)
    rw [hlow]
    cases Nat.beq (Nat.land p 4294967295) 0 with
    | true => rfl
    | false =>
      have hsh : Nat.shiftRight (Nat.land p (Nat.sub (Nat.shiftLeft 1 (Nat.mul 32 (n + 1))) 1)) 32 =
          Nat.land (Nat.shiftRight p 32) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 32 n)) 1) := by
        have hm : Nat.mul 32 (n + 1) = Nat.add (Nat.mul 32 n) 32 := by
          change 32 * (n + 1) = 32 * n + 32; omega
        rw [hm]
        exact shiftRight_land_two_pow_sub_one p 32 (Nat.mul 32 n)
      rw [hsh, ih]

/-- Constant-term (`deg = 0` at word 0) sound lower bound — completely independent of `x`!
    Evaluated at most ONCE per unique 16-bit pointer `p` across ALL `x`s in a `decide +kernel`. -/
def term0 (f : Book) (p : Nat) : Nat :=
  bindN (Nat.shiftRight p 7) fun index =>
  bindN (f.words.get index) fun v =>
  bindN (Nat.land (Nat.shiftRight v (Nat.mul 32 (Nat.land p 127))) 4294967295) fun w =>
  match Nat.beq (Nat.land w 31) 0 with
  | true => Nat.shiftLeft (Nat.shiftRight w 13) (Nat.land (Nat.shiftRight w 5) 255)
  | false => 0

theorem term0_le (x : Nat) (f : Book) (p : Nat) :
    term0 f p ≤
    numer (readSeries 8 (Nat.shiftRight (f.words.get (Nat.shiftRight p 7)) (Nat.mul 32 (Nat.land p 127)))) x := by
  unfold term0
  simp only [bindN_eq]
  set z := Nat.shiftRight (f.words.get (Nat.shiftRight p 7)) (Nat.mul 32 (Nat.land p 127))
  set w := Nat.land z 4294967295
  change (match Nat.beq (Nat.land w 31) 0 with
    | true => Nat.shiftLeft (Nat.shiftRight w 13) (Nat.land (Nat.shiftRight w 5) 255)
    | false => 0) ≤ numer (readSeries 8 z) x
  unfold readSeries
  simp only [bindN_eq]
  cases hw0 : Nat.beq w 0 with
  | true =>
    have hwz : w = 0 := Nat.eq_of_beq_eq_true hw0
    rw [hwz]
    change (match Nat.beq (Nat.land 0 31) 0 with
      | true => Nat.shiftLeft (Nat.shiftRight 0 13) (Nat.land (Nat.shiftRight 0 5) 255)
      | false => 0) ≤ 0
    decide
  | false =>
    rw [if_neg (by decide)]
    simp only [numer, List.foldr_cons]
    cases hd : Nat.beq (Nat.land w 31) 0 with
    | false => exact Nat.zero_le _
    | true =>
      have hd0 : Nat.land (Nat.land z 4294967295) 31 = 0 := Nat.eq_of_beq_eq_true hd
      change Nat.shiftLeft (Nat.shiftRight (Nat.land z 4294967295) 13) (Nat.land (Nat.shiftRight (Nat.land z 4294967295) 5) 255) ≤
        x ^ Nat.land (Nat.land z 4294967295) 31 * Nat.shiftLeft (Nat.shiftRight (Nat.land z 4294967295) 13) (Nat.land (Nat.shiftRight (Nat.land z 4294967295) 5) 255) + _
      rw [hd0, Nat.pow_zero, Nat.one_mul]
      exact Nat.le_add_right _ _

/-- Cached 256-bit word extraction independent of `x`. -/
def getZ (f : Book) (m256 p : Nat) : Nat :=
  bindN (Nat.shiftRight p 7) fun index =>
  bindN (f.words.get index) fun v =>
  Nat.land (Nat.shiftRight v (Nat.mul 32 (Nat.land p 127))) m256

def quoteAt0 : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, p =>
    bindN (Nat.land p 4294967295) fun w =>
    match Nat.beq w 0 with
    | true => 0
    | false =>
      let rest := quoteAt0 n (Nat.shiftRight p 32)
      match Nat.beq (Nat.land w 31) 0 with
      | true => Nat.add (Nat.shiftLeft (Nat.shiftRight w 13) (Nat.land (Nat.shiftRight w 5) 255)) rest
      | false => rest

theorem quoteAt0_eq (n p : Nat) : quoteAt0 n p = numer (readSeries n p) 0 := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [quoteAt0, readSeries, bindN_eq, bindN_eq]
    cases Nat.beq (Nat.land p 4294967295) 0 with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, numer, List.foldr_cons]
      rw [ih]
      cases hd : Nat.land (Nat.land p 4294967295) 31 with
      | zero => change _ + numer (readSeries n (Nat.shiftRight p 32)) 0 = 0 ^ 0 * _ + _; simp [numer]
      | succ k =>
        change numer (readSeries n (Nat.shiftRight p 32)) 0 = 0 ^ (k + 1) * _ + _
        rw [Nat.zero_pow (Nat.succ_pos k), Nat.zero_mul, Nat.zero_add]; rfl

def quoteAt1 : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, p =>
    bindN (Nat.land p 4294967295) fun w =>
    match Nat.beq w 0 with
    | true => 0
    | false =>
      Nat.add (Nat.shiftLeft (Nat.shiftRight w 13) (Nat.land (Nat.shiftRight w 5) 255))
        (quoteAt1 n (Nat.shiftRight p 32))

theorem quoteAt1_eq (n p : Nat) : quoteAt1 n p = numer (readSeries n p) 1 := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [quoteAt1, readSeries, bindN_eq, bindN_eq]
    cases Nat.beq (Nat.land p 4294967295) 0 with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, numer, List.foldr_cons]
      rw [ih]
      change _ + _ = 1 ^ _ * _ + _
      rw [Nat.one_pow, Nat.one_mul]; rfl

def quoteAt2 : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, p =>
    bindN (Nat.land p 4294967295) fun w =>
    match Nat.beq w 0 with
    | true => 0
    | false =>
      Nat.add (Nat.shiftLeft (Nat.shiftRight w 13)
        (Nat.add (Nat.land (Nat.shiftRight w 5) 255) (Nat.land w 31)))
        (quoteAt2 n (Nat.shiftRight p 32))

theorem quoteAt2_eq (n p : Nat) : quoteAt2 n p = numer (readSeries n p) 2 := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [quoteAt2, readSeries, bindN_eq, bindN_eq]
    cases Nat.beq (Nat.land p 4294967295) 0 with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, numer, List.foldr_cons]
      rw [ih]
      congr 1
      rw [nat_shl_eq, nat_shl_eq]
      change _ * 2 ^ (_ + _) = 2 ^ _ * (_ * 2 ^ _)
      rw [Nat.pow_add, Nat.mul_comm (2 ^ _), Nat.mul_left_comm]

def quoteAt4 : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, p =>
    bindN (Nat.land p 4294967295) fun w =>
    match Nat.beq w 0 with
    | true => 0
    | false =>
      Nat.add (Nat.shiftLeft (Nat.shiftRight w 13)
        (Nat.add (Nat.land (Nat.shiftRight w 5) 255) (Nat.shiftLeft (Nat.land w 31) 1)))
        (quoteAt4 n (Nat.shiftRight p 32))

theorem quoteAt4_eq (n p : Nat) : quoteAt4 n p = numer (readSeries n p) 4 := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [quoteAt4, readSeries, bindN_eq, bindN_eq]
    cases Nat.beq (Nat.land p 4294967295) 0 with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, numer, List.foldr_cons]
      rw [ih]
      congr 1
      rw [nat_shl_eq, nat_shl_eq, nat_shl_eq]
      change _ * 2 ^ (_ + _ * 2 ^ 1) = 4 ^ _ * (_ * 2 ^ _)
      have h4 : ∀ d, (4 : Nat) ^ d = 2 ^ (d * 2 ^ 1) := fun d => by
        rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul, Nat.pow_one, Nat.mul_comm]
      rw [Nat.pow_add, h4, Nat.mul_comm (2 ^ _), Nat.mul_left_comm]

def quoteAt8 : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, p =>
    bindN (Nat.land p 4294967295) fun w =>
    match Nat.beq w 0 with
    | true => 0
    | false =>
      Nat.add (Nat.shiftLeft (Nat.shiftRight w 13)
        (Nat.add (Nat.land (Nat.shiftRight w 5) 255) (Nat.mul 3 (Nat.land w 31))))
        (quoteAt8 n (Nat.shiftRight p 32))

theorem quoteAt8_eq (n p : Nat) : quoteAt8 n p = numer (readSeries n p) 8 := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [quoteAt8, readSeries, bindN_eq, bindN_eq]
    cases Nat.beq (Nat.land p 4294967295) 0 with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, numer, List.foldr_cons]
      rw [ih]
      congr 1
      rw [nat_shl_eq, nat_shl_eq]
      change _ * 2 ^ (_ + 3 * _) = 8 ^ _ * (_ * 2 ^ _)
      have h8 : ∀ d, (8 : Nat) ^ d = 2 ^ (3 * d) := fun d => by
        rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_mul]
      rw [Nat.pow_add, h8, Nat.mul_comm (2 ^ _), Nat.mul_left_comm]

/-- General `x`: multiply 64-bit scalars `x^deg * mant` BEFORE shifting left! -/
def quoteAtG (x : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, p =>
    bindN (Nat.land p 4294967295) fun w =>
    match Nat.beq w 0 with
    | true => 0
    | false =>
      Nat.add (Nat.shiftLeft (Nat.mul (Nat.pow x (Nat.land w 31)) (Nat.shiftRight w 13))
        (Nat.land (Nat.shiftRight w 5) 255))
        (quoteAtG x n (Nat.shiftRight p 32))

theorem quoteAtG_eq (x n p : Nat) : quoteAtG x n p = numer (readSeries n p) x := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [quoteAtG, readSeries, bindN_eq, bindN_eq]
    cases Nat.beq (Nat.land p 4294967295) 0 with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, numer, List.foldr_cons]
      rw [ih]
      congr 1
      rw [nat_shl_eq, nat_shl_eq]
      change (x ^ _ * _) * 2 ^ _ = x ^ _ * (_ * 2 ^ _)
      rw [Nat.mul_assoc]

def evalPtrV3 (x : Nat) (f : Book) (m256 p : Nat) : Nat :=
  bindN (getZ f m256 p) fun z =>
  match x with
  | 0 => quoteAt0 8 z
  | 1 => quoteAt1 8 z
  | 2 => quoteAt2 8 z
  | 4 => quoteAt4 8 z
  | 8 => quoteAt8 8 z
  | _ => quoteAtG x 8 z

theorem evalPtrV3_eq (x : Nat) (f : Book) (p : Nat) :
    evalPtrV3 x f (Nat.sub (Nat.shiftLeft 1 256) 1) p =
    numer (readSeries 8 (Nat.shiftRight (f.words.get (Nat.shiftRight p 7)) (Nat.mul 32 (Nat.land p 127)))) x := by
  have hm : Nat.sub (Nat.shiftLeft 1 256) 1 = Nat.sub (Nat.shiftLeft 1 (Nat.mul 32 8)) 1 := rfl
  unfold evalPtrV3 getZ
  simp only [bindN_eq]
  match x with
  | 0 => simp only [quoteAt0_eq, hm, readSeries_mask]
  | 1 => simp only [quoteAt1_eq, hm, readSeries_mask]
  | 2 => simp only [quoteAt2_eq, hm, readSeries_mask]
  | 4 => simp only [quoteAt4_eq, hm, readSeries_mask]
  | 8 => simp only [quoteAt8_eq, hm, readSeries_mask]
  | 3 | 5 | 6 | 7 | _ + 9 => simp only [quoteAtG_eq, hm, readSeries_mask]

/-- Early-stop pointer check: checks `req == 0`, then `req ≤ term0 f p` (shared across ALL `x`!),
    only falling back to full `evalPtrV3 x f m256 p` when `req > term0 f p`. -/
def checkPtrV3 (x : Nat) (f : Book) (m256 req p : Nat) : Bool :=
  match Nat.beq req 0 with
  | true => true
  | false =>
    bindN p fun p =>
    match Nat.ble req (term0 f p) with
    | true => true
    | false => Nat.ble req (evalPtrV3 x f m256 p)

theorem checkPtrV3_sound {x : Nat} {f : Book} {req word i : Nat}
    (h : checkPtrV3 x f (Nat.sub (Nat.shiftLeft 1 256) 1) req (lane 16 word i) = true) :
    Nat.ble req (numer (f.series word i) x) = true := by
  cases req with
  | zero => rfl
  | succ r =>
    unfold checkPtrV3 at h
    simp only [Nat.beq, bindN_eq] at h
    cases ht : Nat.ble (r + 1) (term0 f (lane 16 word i)) with
    | true =>
      have h1 : r + 1 ≤ term0 f (lane 16 word i) := Nat.ble_eq.mp ht
      have h2 := term0_le x f (lane 16 word i)
      exact Nat.ble_eq.mpr (Nat.le_trans h1 h2)
    | false =>
      rw [ht] at h
      rw [evalPtrV3_eq] at h
      exact h

/-! ## 3. Lane Extraction Helpers -/

theorem lane16_eq (word i : Nat) :
    Nat.land (Nat.shiftRight word (Nat.mul 16 i)) 65535 = lane 16 word i := by
  unfold lane
  have h16 : (65535 : Nat) = Nat.sub (Nat.shiftLeft 1 16) 1 := by decide
  rw [h16]
  change (word.shiftRight (16 * i)).land _ = (word.shiftRight (i * 16)).land _
  rw [Nat.mul_comm]

theorem lane16_from_slice (word k j bits : Nat) (hj : 16 * (j + 1) ≤ bits) :
    Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight word (Nat.mul 16 k)) (Nat.sub (Nat.shiftLeft 1 bits) 1)) (Nat.mul 16 j)) 65535 =
    lane 16 word (Nat.add k j) := by
  rw [← lane16_eq]
  apply Nat.eq_of_testBit_eq; intro t
  have h16 : (65535 : Nat) = 2 ^ 16 - 1 := by decide
  have hb : Nat.sub (Nat.shiftLeft 1 bits) 1 = 2 ^ bits - 1 := by simp [Nat.shiftLeft_eq]
  rw [h16, hb]
  change ((((word >>> (16 * k)) &&& (2 ^ bits - 1)) >>> (16 * j)) &&& (2 ^ 16 - 1)).testBit t =
      ((word >>> (16 * (k + j))) &&& (2 ^ 16 - 1)).testBit t
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftRight,
      Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
  by_cases ht : t < 16
  · have htb : 16 * j + t < bits := by omega
    have hidx : 16 * k + (16 * j + t) = 16 * (k + j) + t := by omega
    simp [ht, htb, hidx]
  · simp [ht]

theorem lane16_top_slice (word k j : Nat) :
    Nat.shiftRight (Nat.land (Nat.shiftRight word (Nat.mul 16 k)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 16 (j + 1))) 1)) (Nat.mul 16 j) =
    lane 16 word (Nat.add k j) := by
  rw [← lane16_eq]
  apply Nat.eq_of_testBit_eq; intro t
  have h16 : (65535 : Nat) = 2 ^ 16 - 1 := by decide
  have hb : Nat.sub (Nat.shiftLeft 1 (Nat.mul 16 (j + 1))) 1 = 2 ^ (16 * (j + 1)) - 1 := by
    simp [Nat.shiftLeft_eq]
  rw [h16, hb]
  change (((word >>> (16 * k)) &&& (2 ^ (16 * (j + 1)) - 1)) >>> (16 * j)).testBit t =
      ((word >>> (16 * (k + j))) &&& (2 ^ 16 - 1)).testBit t
  rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftRight,
      Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
  by_cases ht : t < 16
  · have htb : 16 * j + t < 16 * (j + 1) := by omega
    have hidx : 16 * k + (16 * j + t) = 16 * (k + j) + t := by omega
    simp [ht, htb, hidx]
  · have htb : ¬ (16 * j + t < 16 * (j + 1)) := by omega
    simp [ht, htb]

/-! ## 4. `Q192`-Cancelled `many2` / `many3From2` & `offerW3` -/

theorem pay_eq (x n : Nat) (b : Bill) (z : Nat) (u v w : Series) :
    (if b.pref ≤ divCeil b.compact z + b.wide then Nat.ble b.pref (numer w x)
     else Nat.ble (divCeil b.direct z) (numer u x) &&
          Nat.ble (divCeil (b.compact - b.direct) z) (numer v x) &&
          Nat.ble b.wide (numer w x)) =
    buy x (if b.pref ≤ divCeil b.compact z + b.wide then [⟨-1,3,0,b.pref,0⟩]
      else [⟨4,1,2*n,divCeil b.direct z,0⟩, ⟨4,1,3*n,divCeil (b.compact-b.direct) z,0⟩,
        ⟨-1,3,0,b.wide,0⟩]) [⟨4,1,2*n,u,[]⟩, ⟨4,1,3*n,v,[]⟩, ⟨-1,3,0,w,[]⟩] := by
  split <;> simp only [buy, Entry.matches, AggregateCurve.check, Nat.beq_refl, Bool.and_true,
    Bool.and_assoc, beq_self_eq_true, show ((-1 : Int) == 4) = false from rfl,
    show Nat.ble 0 (numer [] x) = true from rfl, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem lines_eq (x : Nat) (s t u v w y z : Series) (b : SingletonBill) (c : Nat) (alt : Bool) :
    (if alt then Nat.ble c (numer y x) && Nat.ble c (numer z x)
     else Nat.ble b.one (numer s x) && Nat.ble b.two (numer t x) && Nat.ble b.three (numer u x) &&
      (if b.keep then Nat.ble b.rem (numer v x) && Nat.ble b.deep (numer w x)
       else Nat.ble b.rem (numer y x) && Nat.ble b.deep (numer z x))) =
    buy x (if alt then [⟨-1, 2, 0, c, c⟩] else b.lines)
      [⟨1,1,1,s,[]⟩, ⟨2,1,2,t,[]⟩, ⟨3,1,3,u,[]⟩, ⟨-2,2,0,v,w⟩, ⟨-1,2,0,y,z⟩] := by
  have zero (a : Nat) : Nat.ble 0 a = true := Nat.ble_eq.mpr (Nat.zero_le a)
  cases alt
  · rcases b with ⟨i,j,k,r,d,keep⟩
    cases keep <;> by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases hk : k = 0 <;>
      by_cases h : r ≠ 0 ∨ d ≠ 0
    all_goals
      first | have hz : r = 0 ∧ d = 0 := by simpa only [not_or, not_not] using h
              obtain ⟨rfl,rfl⟩ := hz
            | skip
      simp [SingletonBill.lines, Line.live, hi, hj, hk, h, buy, Entry.matches,
        AggregateCurve.check, zero, Nat.beq_refl, Bool.and_assoc]
  · simp [buy, Entry.matches, AggregateCurve.check, Nat.beq_refl]

private theorem buy_empty_aux (x v : Nat) :
    buy x [⟨0, 0, 0, v, 0⟩] [⟨0, 0, 0, [(0, v)], []⟩] = true := by
  have h1 : numer [(0, v)] x = v := by
    change x ^ 0 * v + 0 = v; rw [Nat.pow_zero, Nat.one_mul, Nat.add_zero]
  have h2 : numer [] x = 0 := rfl
  have hvv : Nat.ble v v = true := Nat.ble_eq.mpr (Nat.le_refl v)
  simp only [buy, Entry.matches, AggregateCurve.check, h1, h2, hvv,
    beq_self_eq_true, Nat.beq_refl, Bool.and_true, ↓reduceIte]
  rfl

theorem buy_empty_true (x : Nat) (f : Book) (row d a : Nat) :
    buy x [⟨0, 0, 0, Q192, 0⟩] (f.entries row d a 0) = true := by
  unfold Book.entries
  rw [show Nat.beq 0 0 = true from rfl, if_pos rfl]
  exact buy_empty_aux x Q192

structure ChargeT where
  c : Charges
  tot : Nat

structure Prefix2 where
  pref : Nat
  direct : Nat
  compact : Nat
  wide : Nat

theorem accumulate_one (c0 : Charges) :
    accumulate [c0] = ⟨c0.broad, c0.direct, c0.direct + c0.delayed, c0.remaining⟩ := by
  unfold accumulate Bill.add Bill.initial
  simp only [List.foldl_cons, List.foldl_nil, Nat.one_mul, Nat.zero_mul, Nat.zero_add, divCeil_Q192_mul]

private theorem accumulate_two (c0 c1 : Charges) :
    accumulate [c0, c1] =
      ⟨divQ192 (Nat.mul c0.broad c1.broad),
       Nat.mul c0.direct c1.direct,
       Nat.mul (Nat.add c0.direct c0.delayed) (Nat.add c1.direct c1.delayed),
       divQ192 (Nat.add (Nat.mul c0.remaining (Nat.add c1.direct c1.delayed)) (Nat.mul c0.broad c1.remaining))⟩ := by
  have hstep : accumulate [c0, c1] = Bill.add (accumulate [c0]) c1 := rfl
  rw [hstep, accumulate_one]
  unfold Bill.add
  simp only [divQ192_eq]; rfl

private theorem accumulate_three (c0 c1 c2 : Charges) :
    let b2 := accumulate [c0, c1]
    accumulate [c0, c1, c2] =
      ⟨divQ192 (Nat.mul b2.pref c2.broad),
       Nat.mul b2.direct c2.direct,
       Nat.mul b2.compact (Nat.add c2.direct c2.delayed),
       divQ192 (Nat.add (Nat.mul b2.wide (Nat.add c2.direct c2.delayed)) (Nat.mul b2.pref c2.remaining))⟩ := by
  unfold accumulate
  rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil]
  change Bill.add (accumulate [c0, c1]) c2 = _
  unfold Bill.add
  simp only [divQ192_eq]; rfl

def withPrefix2 (x0 x1 : ChargeT) (k : Prefix2 → Bool) : Bool :=
  bindN (divQ192 (Nat.mul x0.c.broad x1.c.broad)) fun pref =>
  bindN (Nat.mul x0.tot x1.tot) fun comp =>
  bindN (divQ192 (Nat.add (Nat.mul x0.c.remaining x1.tot) (Nat.mul x0.c.broad x1.c.remaining))) fun wide =>
  k ⟨pref, Nat.mul x0.c.direct x1.c.direct, comp, wide⟩

def check2W (x : Nat) (f : Book) (m256 w k3 : Nat) (p2 : Prefix2) : Bool :=
  match Nat.ble p2.pref (Nat.add (divQ192 p2.compact) p2.wide) with
  | true =>
    checkPtrV3 x f m256 p2.pref (Nat.land (Nat.shiftRight w (Nat.mul 16 (Nat.add k3 2))) 65535)
  | false =>
    bindN p2.direct fun d1 =>
    bindN (Nat.land (Nat.shiftRight w (Nat.mul 16 k3)) 281474976710655) fun u =>
    checkPtrV3 x f m256 (divQ192 d1) (Nat.land u 65535) &&
    checkPtrV3 x f m256 (divQ192 (Nat.sub p2.compact d1)) (Nat.land (Nat.shiftRight u 16) 65535) &&
    checkPtrV3 x f m256 p2.wide (Nat.shiftRight u 32)

def check3Body (x : Nat) (f : Book) (m256 w k3 pref d1 comp wide : Nat) : Bool :=
  match Nat.ble pref (Nat.add (divQ384 comp) wide) with
  | true =>
    checkPtrV3 x f m256 pref (Nat.land (Nat.shiftRight w (Nat.mul 16 (Nat.add k3 2))) 65535)
  | false =>
    bindN d1 fun d1 =>
    bindN (Nat.land (Nat.shiftRight w (Nat.mul 16 k3)) 281474976710655) fun u =>
    checkPtrV3 x f m256 (divQ384 d1) (Nat.land u 65535) &&
    checkPtrV3 x f m256 (divQ384 (Nat.sub comp d1)) (Nat.land (Nat.shiftRight u 16) 65535) &&
    checkPtrV3 x f m256 wide (Nat.shiftRight u 32)

def check3W (x : Nat) (f : Book) (m256 w k3 : Nat) (p2 : Prefix2) (x2 : ChargeT) : Bool :=
  bindN (divQ192 (Nat.mul p2.pref x2.c.broad)) fun pref =>
  bindN (divQ192 (Nat.add (Nat.mul p2.wide x2.tot) (Nat.mul p2.pref x2.c.remaining))) fun wide =>
  bindN (Nat.mul p2.compact x2.tot) fun comp =>
  check3Body x f m256 w k3 pref (Nat.mul p2.direct x2.c.direct) comp wide

private theorem checkManyBill_split (x n : Nat) (f : Book) (row d a : Nat) (b : Bill) (z : Nat)
    (hn : 2 ≤ n)
    (ht : b.pref ≤ divCeil b.compact z + b.wide →
      checkPtrV3 x f (Nat.sub (Nat.shiftLeft 1 256) 1) b.pref
        (Nat.land (Nat.shiftRight (f.pointers.get row) (Nat.mul 16 (Nat.add (Nat.mul (Nat.add (Nat.mul d 11) a) 3) 2))) 65535) = true)
    (hf : ¬ b.pref ≤ divCeil b.compact z + b.wide →
      (checkPtrV3 x f (Nat.sub (Nat.shiftLeft 1 256) 1) (divCeil b.direct z)
        (Nat.land (Nat.land (Nat.shiftRight (f.pointers.get row) (Nat.mul 16 (Nat.mul (Nat.add (Nat.mul d 11) a) 3))) 281474976710655) 65535) &&
       checkPtrV3 x f (Nat.sub (Nat.shiftLeft 1 256) 1) (divCeil (Nat.sub b.compact b.direct) z)
        (Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight (f.pointers.get row) (Nat.mul 16 (Nat.mul (Nat.add (Nat.mul d 11) a) 3))) 281474976710655) 16) 65535) &&
       checkPtrV3 x f (Nat.sub (Nat.shiftLeft 1 256) 1) b.wide
        (Nat.shiftRight (Nat.land (Nat.shiftRight (f.pointers.get row) (Nat.mul 16 (Nat.mul (Nat.add (Nat.mul d 11) a) 3))) 281474976710655) 32)) = true) :
    buy x (if b.pref ≤ divCeil b.compact z + b.wide then [⟨-1,3,0,b.pref,0⟩]
      else [⟨4,1,2*n,divCeil b.direct z,0⟩, ⟨4,1,3*n,divCeil (b.compact-b.direct) z,0⟩, ⟨-1,3,0,b.wide,0⟩])
      (f.entries row d a n) = true := by
  have h0 : Nat.beq n 0 = false := by apply Bool.eq_false_iff.mpr; intro h'; have := Nat.eq_of_beq_eq_true h'; omega
  have h1 : Nat.beq n 1 = false := by apply Bool.eq_false_iff.mpr; intro h'; have := Nat.eq_of_beq_eq_true h'; omega
  have h48 : (281474976710655 : Nat) = Nat.sub (Nat.shiftLeft 1 (Nat.mul 16 3)) 1 := by decide
  set w := f.pointers.get row
  set k3 := Nat.mul (Nat.add (Nat.mul d 11) a) 3
  have hl0 : Nat.land (Nat.land (Nat.shiftRight w (Nat.mul 16 k3)) 281474976710655) 65535 = lane 16 w k3 := by
    rw [h48]; have hh := lane16_from_slice w k3 0 48 (by decide); simpa [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_zero] using hh
  have hl1 : Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight w (Nat.mul 16 k3)) 281474976710655) 16) 65535 = lane 16 w (Nat.add k3 1) := by
    rw [h48]; exact lane16_from_slice w k3 1 48 (by decide)
  have hl2 : Nat.shiftRight (Nat.land (Nat.shiftRight w (Nat.mul 16 k3)) 281474976710655) 32 = lane 16 w (Nat.add k3 2) := by
    rw [h48]; exact lane16_top_slice w k3 2
  simp only [Book.entries, bindN_eq, h0, h1, Bool.false_eq_true, ↓reduceIte]
  rw [← pay_eq x n b z (f.series w k3) (f.series w (k3 + 1)) (f.series w (k3 + 2))]
  by_cases hle : b.pref ≤ divCeil b.compact z + b.wide
  · rw [if_pos hle]
    have h' := ht hle; rw [lane16_eq] at h'; exact checkPtrV3_sound h'
  · rw [if_neg hle]
    have h' := hf hle; rw [hl0, hl1, hl2] at h'
    simp only [Bool.and_eq_true] at h' ⊢
    exact ⟨⟨checkPtrV3_sound h'.1.1, checkPtrV3_sound h'.1.2⟩, checkPtrV3_sound h'.2⟩

private theorem checkManyBill_sound (x n : Nat) (f : Book) (row d a : Nat) (b : Bill) (z : Nat)
    (hn : 2 ≤ n) (w : Nat) (hw : w = f.pointers.get row)
    (k3 : Nat) (hk3 : k3 = Nat.mul (Nat.add (Nat.mul d 11) a) 3)
    (h : (match Nat.ble b.pref (Nat.add (divCeil b.compact z) b.wide) with
      | true => checkPtrV3 x f (Nat.sub (Nat.shiftLeft 1 256) 1) b.pref (Nat.land (Nat.shiftRight w (Nat.mul 16 (Nat.add k3 2))) 65535)
      | false =>
        checkPtrV3 x f (Nat.sub (Nat.shiftLeft 1 256) 1) (divCeil b.direct z) (Nat.land (Nat.land (Nat.shiftRight w (Nat.mul 16 k3)) 281474976710655) 65535) &&
        checkPtrV3 x f (Nat.sub (Nat.shiftLeft 1 256) 1) (divCeil (Nat.sub b.compact b.direct) z) (Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight w (Nat.mul 16 k3)) 281474976710655) 16) 65535) &&
        checkPtrV3 x f (Nat.sub (Nat.shiftLeft 1 256) 1) b.wide (Nat.shiftRight (Nat.land (Nat.shiftRight w (Nat.mul 16 k3)) 281474976710655) 32)) = true) :
    buy x (if b.pref ≤ divCeil b.compact z + b.wide then [⟨-1,3,0,b.pref,0⟩]
      else [⟨4,1,2*n,divCeil b.direct z,0⟩, ⟨4,1,3*n,divCeil (b.compact-b.direct) z,0⟩, ⟨-1,3,0,b.wide,0⟩])
      (f.entries row d a n) = true := by
  subst hw hk3
  have h0 : Nat.beq n 0 = false := by apply Bool.eq_false_iff.mpr; intro h'; have := Nat.eq_of_beq_eq_true h'; omega
  have h1 : Nat.beq n 1 = false := by apply Bool.eq_false_iff.mpr; intro h'; have := Nat.eq_of_beq_eq_true h'; omega
  have h48 : (281474976710655 : Nat) = Nat.sub (Nat.shiftLeft 1 (Nat.mul 16 3)) 1 := by decide
  set w := f.pointers.get row
  set k3 := Nat.mul (Nat.add (Nat.mul d 11) a) 3
  have hl0 : Nat.land (Nat.land (Nat.shiftRight w (Nat.mul 16 k3)) 281474976710655) 65535 = lane 16 w k3 := by
    rw [h48]; have hh := lane16_from_slice w k3 0 48 (by decide); simpa [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_zero] using hh
  have hl1 : Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight w (Nat.mul 16 k3)) 281474976710655) 16) 65535 = lane 16 w (Nat.add k3 1) := by
    rw [h48]; exact lane16_from_slice w k3 1 48 (by decide)
  have hl2 : Nat.shiftRight (Nat.land (Nat.shiftRight w (Nat.mul 16 k3)) 281474976710655) 32 = lane 16 w (Nat.add k3 2) := by
    rw [h48]; exact lane16_top_slice w k3 2
  simp only [Book.entries, bindN_eq, h0, h1, Bool.false_eq_true, ↓reduceIte]
  rw [← pay_eq x n b z (f.series w k3) (f.series w (k3 + 1)) (f.series w (k3 + 2))]
  have hadd : Nat.add (divCeil b.compact z) b.wide = divCeil b.compact z + b.wide := rfl
  rw [hadd] at h
  cases hb : Nat.ble b.pref (divCeil b.compact z + b.wide) with
  | true =>
    rw [hb, lane16_eq] at h
    rw [if_pos (Nat.ble_eq.mp hb)]
    exact checkPtrV3_sound h
  | false =>
    rw [hb, hl0, hl1, hl2] at h
    have hn' : ¬ b.pref ≤ divCeil b.compact z + b.wide := by
      intro hle; have := Nat.ble_eq.mpr hle; rw [hb] at this; cases this
    rw [if_neg hn']
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨⟨checkPtrV3_sound h.1.1, checkPtrV3_sound h.1.2⟩, checkPtrV3_sound h.2⟩

private theorem check2W_aux (x : Nat) (f : Book) (row d a : Nat) (b : Bill)
    (h : check2W x f (Nat.sub (Nat.shiftLeft 1 256) 1) (f.pointers.get row)
        (Nat.mul (Nat.add (Nat.mul d 11) a) 3) ⟨b.pref, b.direct, b.compact, b.wide⟩ = true) :
    buy x (if b.pref ≤ divCeil b.compact Q192 + b.wide then [⟨-1,3,0,b.pref,0⟩]
      else [⟨4,1,2*2,divCeil b.direct Q192,0⟩, ⟨4,1,3*2,divCeil (b.compact-b.direct) Q192,0⟩, ⟨-1,3,0,b.wide,0⟩])
      (f.entries row d a 2) = true := by
  unfold check2W at h
  simp only [bindN_eq, divQ192_eq] at h
  exact checkManyBill_sound x 2 f row d a b Q192 (by decide) _ rfl _ rfl h

theorem manyFees_of_len (cs : List Charges) (n : Nat) (hn : cs.length = n) (z : Nat) (hz : Q192 ^ (n - 1) = z) :
    manyFees cs =
      let b := accumulate cs
      if b.pref ≤ divCeil b.compact z + b.wide then [⟨-1,3,0,b.pref,0⟩]
      else [⟨4,1,2*n,divCeil b.direct z,0⟩, ⟨4,1,3*n,divCeil (b.compact-b.direct) z,0⟩, ⟨-1,3,0,b.wide,0⟩] := by
  unfold manyFees
  rw [hn, hz]

theorem check2W_sound {x : Nat} {f : Book} {row d a : Nat} {c0 c1 : Charges}
    {p2 : Prefix2} (hp : p2 = ⟨(accumulate [c0, c1]).pref, (accumulate [c0, c1]).direct,
        (accumulate [c0, c1]).compact, (accumulate [c0, c1]).wide⟩)
    (h : check2W x f (Nat.sub (Nat.shiftLeft 1 256) 1) (f.pointers.get row)
        (Nat.mul (Nat.add (Nat.mul d 11) a) 3) p2 = true) :
    buy x (manyFees [c0, c1]) (f.entries row d a 2) = true := by
  subst hp
  rw [manyFees_of_len [c0, c1] 2 rfl Q192 (Nat.pow_one Q192)]
  exact check2W_aux x f row d a (accumulate [c0, c1]) h

private theorem check3Body_sound (x : Nat) (f : Book) (row d a : Nat) (b : Bill)
    (h : check3Body x f (Nat.sub (Nat.shiftLeft 1 256) 1) (f.pointers.get row)
        (Nat.mul (Nat.add (Nat.mul d 11) a) 3) b.pref b.direct b.compact b.wide = true) :
    buy x (if b.pref ≤ divCeil b.compact Q384 + b.wide then [⟨-1,3,0,b.pref,0⟩]
      else [⟨4,1,2*3,divCeil b.direct Q384,0⟩, ⟨4,1,3*3,divCeil (b.compact-b.direct) Q384,0⟩, ⟨-1,3,0,b.wide,0⟩])
      (f.entries row d a 3) = true := by
  unfold check3Body at h
  simp only [bindN_eq, divQ384_eq] at h
  exact checkManyBill_sound x 3 f row d a b Q384 (by decide) _ rfl _ rfl h

private theorem check3W_aux (x : Nat) (f : Book) (row d a : Nat) (b2 : Bill) (c2 : Charges)
    (h : check3W x f (Nat.sub (Nat.shiftLeft 1 256) 1) (f.pointers.get row)
        (Nat.mul (Nat.add (Nat.mul d 11) a) 3) ⟨b2.pref, b2.direct, b2.compact, b2.wide⟩
        ⟨c2, Nat.add c2.direct c2.delayed⟩ = true) :
    buy x (if (Bill.add b2 c2).pref ≤ divCeil (Bill.add b2 c2).compact Q384 + (Bill.add b2 c2).wide then [⟨-1,3,0,(Bill.add b2 c2).pref,0⟩]
      else [⟨4,1,2*3,divCeil (Bill.add b2 c2).direct Q384,0⟩, ⟨4,1,3*3,divCeil ((Bill.add b2 c2).compact-(Bill.add b2 c2).direct) Q384,0⟩, ⟨-1,3,0,(Bill.add b2 c2).wide,0⟩])
      (f.entries row d a 3) = true := by
  have hp : divQ192 (Nat.mul b2.pref c2.broad) = (Bill.add b2 c2).pref := divQ192_eq _
  have hd1 : Nat.mul b2.direct c2.direct = (Bill.add b2 c2).direct := rfl
  have hc : Nat.mul b2.compact (Nat.add c2.direct c2.delayed) = (Bill.add b2 c2).compact := rfl
  have hw : divQ192 (Nat.add (Nat.mul b2.wide (Nat.add c2.direct c2.delayed)) (Nat.mul b2.pref c2.remaining)) = (Bill.add b2 c2).wide := divQ192_eq _
  unfold check3W at h
  dsimp only at h
  rw [bindN_eq, bindN_eq, bindN_eq, hp, hw, hc, hd1] at h
  exact check3Body_sound x f row d a (Bill.add b2 c2) h

theorem check3W_sound {x : Nat} {f : Book} {row d a : Nat} {c0 c1 c2 : Charges}
    {p2 : Prefix2} (hp : p2 = ⟨(accumulate [c0, c1]).pref, (accumulate [c0, c1]).direct,
        (accumulate [c0, c1]).compact, (accumulate [c0, c1]).wide⟩)
    {x2 : ChargeT} (hx2 : x2 = ⟨c2, Nat.add c2.direct c2.delayed⟩)
    (h : check3W x f (Nat.sub (Nat.shiftLeft 1 256) 1) (f.pointers.get row)
        (Nat.mul (Nat.add (Nat.mul d 11) a) 3) p2 x2 = true) :
    buy x (manyFees [c0, c1, c2]) (f.entries row d a 3) = true := by
  subst hp hx2
  have hq384 : Q192 ^ (3 - 1) = Q384 := by unfold Q384; exact congrArg (Q192 ^ ·) (rfl : 3 - 1 = 2)
  rw [manyFees_of_len [c0, c1, c2] 3 rfl Q384 hq384]
  have hacc : accumulate [c0, c1, c2] = Bill.add (accumulate [c0, c1]) c2 := rfl
  rw [hacc]
  exact check3W_aux x f row d a (accumulate [c0, c1]) c2 h

def offerW3 (x : Nat) (f : Book) (m256 m112 w k7 : Nat) (b : SingletonBill) (altW : Nat) (alt : Bool) : Bool :=
  match alt with
  | true =>
    bindN (Nat.land (Nat.shiftRight w (Nat.mul 16 (Nat.add k7 5))) 4294967295) fun u =>
    checkPtrV3 x f m256 altW (Nat.land u 65535) &&
    checkPtrV3 x f m256 altW (Nat.shiftRight u 16)
  | false =>
    bindN (Nat.land (Nat.shiftRight w (Nat.mul 16 k7)) m112) fun u =>
    checkPtrV3 x f m256 b.one (Nat.land u 65535) &&
    checkPtrV3 x f m256 b.two (Nat.land (Nat.shiftRight u 16) 65535) &&
    checkPtrV3 x f m256 b.three (Nat.land (Nat.shiftRight u 32) 65535) &&
    (match b.keep with
     | true =>
       checkPtrV3 x f m256 b.rem (Nat.land (Nat.shiftRight u 48) 65535) &&
       checkPtrV3 x f m256 b.deep (Nat.land (Nat.shiftRight u 64) 65535)
     | false =>
       checkPtrV3 x f m256 b.rem (Nat.land (Nat.shiftRight u 80) 65535) &&
       checkPtrV3 x f m256 b.deep (Nat.shiftRight u 96))

theorem offerW3_sound {x : Nat} {f : Book} {row d a : Nat} {b : SingletonBill} {altW : Nat} {alt : Bool}
    (h : offerW3 x f (Nat.sub (Nat.shiftLeft 1 256) 1) (Nat.sub (Nat.shiftLeft 1 112) 1)
      (f.pointers.get row) (Nat.mul (Nat.add (Nat.mul d 11) a) 7) b altW alt = true) :
    buy x (if alt then [⟨-1, 2, 0, altW, altW⟩] else b.lines) (f.entries row d a 1) = true := by
  set w := f.pointers.get row
  set k7 := Nat.mul (Nat.add (Nat.mul d 11) a) 7
  have h32 : (4294967295 : Nat) = Nat.sub (Nat.shiftLeft 1 (Nat.mul 16 2)) 1 := by decide
  have ha0 : Nat.land (Nat.land (Nat.shiftRight w (Nat.mul 16 (Nat.add k7 5))) 4294967295) 65535 = lane 16 w (Nat.add k7 5) := by
    rw [h32]; have hh := lane16_from_slice w (Nat.add k7 5) 0 32 (by decide); simpa [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_zero] using hh
  have ha1 : Nat.shiftRight (Nat.land (Nat.shiftRight w (Nat.mul 16 (Nat.add k7 5))) 4294967295) 16 = lane 16 w (Nat.add k7 6) := by
    rw [h32]; have hh := lane16_top_slice w (Nat.add k7 5) 1; simpa [Nat.add_assoc] using hh
  have h112 : Nat.sub (Nat.shiftLeft 1 112) 1 = Nat.sub (Nat.shiftLeft 1 (Nat.mul 16 7)) 1 := rfl
  have hl0 : Nat.land (Nat.land (Nat.shiftRight w (Nat.mul 16 k7)) (Nat.sub (Nat.shiftLeft 1 112) 1)) 65535 = lane 16 w k7 := by
    have hh := lane16_from_slice w k7 0 112 (by decide); simpa [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_zero] using hh
  have hl1 : Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight w (Nat.mul 16 k7)) (Nat.sub (Nat.shiftLeft 1 112) 1)) 16) 65535 = lane 16 w (Nat.add k7 1) :=
    lane16_from_slice w k7 1 112 (by decide)
  have hl2 : Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight w (Nat.mul 16 k7)) (Nat.sub (Nat.shiftLeft 1 112) 1)) 32) 65535 = lane 16 w (Nat.add k7 2) :=
    lane16_from_slice w k7 2 112 (by decide)
  have hl3 : Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight w (Nat.mul 16 k7)) (Nat.sub (Nat.shiftLeft 1 112) 1)) 48) 65535 = lane 16 w (Nat.add k7 3) :=
    lane16_from_slice w k7 3 112 (by decide)
  have hl4 : Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight w (Nat.mul 16 k7)) (Nat.sub (Nat.shiftLeft 1 112) 1)) 64) 65535 = lane 16 w (Nat.add k7 4) :=
    lane16_from_slice w k7 4 112 (by decide)
  have hl5 : Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight w (Nat.mul 16 k7)) (Nat.sub (Nat.shiftLeft 1 112) 1)) 80) 65535 = lane 16 w (Nat.add k7 5) :=
    lane16_from_slice w k7 5 112 (by decide)
  have hl6 : Nat.shiftRight (Nat.land (Nat.shiftRight w (Nat.mul 16 k7)) (Nat.sub (Nat.shiftLeft 1 112) 1)) 96 = lane 16 w (Nat.add k7 6) := by
    rw [h112]; exact lane16_top_slice w k7 6
  simp only [Book.entries, bindN_eq, show (Nat.beq 1 0) = false from rfl, show (Nat.beq 1 1) = true from rfl,
    Bool.false_eq_true, ↓reduceIte]
  rw [← lines_eq x (f.series w k7) (f.series w (k7+1)) (f.series w (k7+2))
      (f.series w (k7+3)) (f.series w (k7+4)) (f.series w (k7+5)) (f.series w (k7+6)) b altW alt]
  unfold offerW3 at h
  cases alt with
  | true =>
    simp only [bindN_eq, ha0, ha1, Bool.and_eq_true] at h
    simp only [↓reduceIte, Bool.and_eq_true]
    exact ⟨checkPtrV3_sound h.1, checkPtrV3_sound h.2⟩
  | false =>
    simp only [bindN_eq, hl0, hl1, hl2, hl3, hl4, hl5, hl6, Bool.and_eq_true] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
    cases hk : b.keep with
    | true =>
      rw [hk] at h
      simp only [↓reduceIte, Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨checkPtrV3_sound h.1.1.1, checkPtrV3_sound h.1.1.2⟩, checkPtrV3_sound h.1.2⟩,
        ⟨checkPtrV3_sound h.2.1, checkPtrV3_sound h.2.2⟩⟩
    | false =>
      rw [hk] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨checkPtrV3_sound h.1.1.1, checkPtrV3_sound h.1.1.2⟩, checkPtrV3_sound h.1.2⟩,
        ⟨checkPtrV3_sound h.2.1, checkPtrV3_sound h.2.2⟩⟩

/-! ## 5. Zero-`buildDeepContext` Needs, Closed-Form `quadV3`, and Hoisted `PinRow` -/

def cost1 (w0 w1 v0 v1 : Nat) : Nat :=
  let s0 := match Nat.beq w0 0 with | true => 0 | false => Nat.mul w0 v0
  let s1 := match Nat.beq w1 0 with | true => s0 | false => Nat.add s0 (Nat.mul w1 v1)
  fdivCeil s1 2040

def cost2 (w0 w1 w2 v0 v1 v2 : Nat) : Nat :=
  let s0 := match Nat.beq w0 0 with | true => 0 | false => Nat.mul w0 v0
  let s1 := match Nat.beq w1 0 with | true => s0 | false => Nat.add s0 (Nat.mul w1 v1)
  let s2 := match Nat.beq w2 0 with | true => s1 | false => Nat.add s1 (Nat.mul w2 v2)
  fdivCeil s2 4161600

private theorem nat_zero_add (x : Nat) : Nat.add 0 x = x := Nat.zero_add x

private theorem ite_beq_zero (w x y : Nat) :
    (if w = 0 then x else y) = (match Nat.beq w 0 with | true => x | false => y) := by
  cases w <;> rfl

theorem cost1_guard (w0 w1 v0 v1 : Nat) :
    cost1 w0 w1 (match Nat.beq w0 0 with | true => 0 | false => v0)
      (match Nat.beq w1 0 with | true => 0 | false => v1) = cost1 w0 w1 v0 v1 := by
  unfold cost1; cases Nat.beq w0 0 <;> cases Nat.beq w1 0 <;> rfl

theorem cost2_guard (w0 w1 w2 : Nat) (b0 b1 b2 : Bool) (v0 v1 v2 : Nat)
    (h0 : b0 = true → w0 = 0) (h1 : b1 = true → w1 = 0) (h2 : b2 = true → w2 = 0) :
    cost2 w0 w1 w2 (if b0 then 0 else v0) (if b1 then 0 else v1) (if b2 then 0 else v2) =
    cost2 w0 w1 w2 v0 v1 v2 := by
  unfold cost2
  cases b0 <;> cases b1 <;> cases b2 <;> dsimp only
  all_goals
    try rw [h0 rfl, show Nat.beq 0 0 = true from rfl]
    try rw [h1 rfl, show Nat.beq 0 0 = true from rfl]
    try rw [h2 rfl, show Nat.beq 0 0 = true from rfl]
    try rfl

private theorem paySome1_eq (R : AggregatePrefix.Charge) (e m h first w0 w1 : Nat) (s : Sector) :
    AggregatePrefix.paySome R e m h 1 first [w0, w1] s =
    cost1 w0 w1 (R e m h s 1 false first 0) (R e m h s 1 false first 1) := by
  unfold AggregatePrefix.paySome cost1
  have hr : List.range [w0, w1].length = [0, 1] := rfl
  rw [hr]
  simp only [List.foldl_cons, List.foldl_nil, bindN_eq, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, Nat.pow_one]
  cases Nat.beq w0 0 <;> cases Nat.beq w1 0 <;> simp only [nat_zero_add]

private theorem paySome2_eq (R : AggregatePrefix.Charge) (e m h first w0 w1 w2 : Nat) (s : Sector) :
    AggregatePrefix.paySome R e m h 2 first [w0, w1, w2] s =
    cost2 w0 w1 w2 (R e m h s 2 false first 0) (R e m h s 2 false first 1) (R e m h s 2 false first 2) := by
  unfold AggregatePrefix.paySome cost2
  have hr : List.range [w0, w1, w2].length = [0, 1, 2] := rfl
  have h2 : (2040 : Nat) ^ 2 = 4161600 := by decide
  rw [hr, h2]
  simp only [List.foldl_cons, List.foldl_nil, bindN_eq, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  cases Nat.beq w0 0 <;> cases Nat.beq w1 0 <;> cases Nat.beq w2 0 <;> simp only [nat_zero_add]

private theorem nat_one_mul (x : Nat) : Nat.mul 1 x = x := Nat.one_mul x

private theorem paySome0_eq (R : AggregatePrefix.Charge) (e m h first : Nat) (s : Sector) :
    AggregatePrefix.paySome R e m h 0 first [1] s = R e m h s 0 false first 0 := by
  unfold AggregatePrefix.paySome
  have hr : List.range ([1] : List Nat).length = [0] := rfl
  rw [hr]
  simp only [List.foldl_cons, List.foldl_nil, bindN_eq, List.getD, List.getElem?_cons_zero,
    Option.getD_some, show Nat.beq 1 0 = false from rfl, nat_zero_add, nat_one_mul,
    Nat.pow_zero, fdivCeil_eq, divCeil]
  omega

private theorem payNone1_eq (R : AggregatePrefix.Charge) (e m h first w0 w1 : Nat) :
    AggregatePrefix.payNone R e m h 1 first [w0, w1] =
    cost1 w0 w1
      (fmin (R e m h .N 1 true first 0) (divQ192 (Nat.mul (R e m h .P 1 false first 0) (R e m h .S 1 false first 0))))
      (fmin (R e m h .N 1 true first 1) (divQ192 (Nat.mul (R e m h .P 1 false first 1) (R e m h .S 1 false first 1)))) := by
  unfold AggregatePrefix.payNone cost1
  have hr : List.range [w0, w1].length = [0, 1] := rfl
  rw [hr]
  simp only [List.foldl_cons, List.foldl_nil, bindN_eq, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, Nat.pow_one, fdivCeil_eq, divQ192_eq]
  cases Nat.beq w0 0 <;> cases Nat.beq w1 0 <;> simp only [nat_zero_add]

private def factor (a c i : Nat) := Nat.mul a (Nat.sub c i)

private theorem cold (a c i : Nat) : (if i ≤ c then a * (c - i) else 0) = factor a c i := by
  change _ = a * (c - i); split
  · rfl
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.mul_zero]

private theorem hot (a h i k : Nat) : (if i < h then a * (h - i) * k else 0) = factor a h i * k := by
  change _ = a * (h - i) * k; split
  · rfl
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.mul_zero, Nat.zero_mul]

private theorem pw1 (m h k : Nat) : deeperPinweights m h [k] = [m - h, h * k] := by
  simp [deeperPinweights, deeperPinweightsGo, List.range_succ, List.getD]
  cases h <;> simp

private theorem pw2 (m h k l : Nat) :
    deeperPinweights m h [k, l] =
      [(m - h) * (m - h - 1), h * k * (m - h) + (m - h) * h * l, h * k * (h - 1) * l] := by
  have h1 : deeperPinweights m h [k, l] = deeperPinweightsGo m h 1 [m - h, h * k] [l] := by
    simp [deeperPinweights, deeperPinweightsGo, List.range_succ, List.getD]
    cases h <;> simp
  rw [h1]
  simp [deeperPinweightsGo, List.range_succ, List.getD, cold, hot, factor]
  cases h <;> simp

private theorem pw3 (m h k l r : Nat) :
    deeperPinweights m h [k, l, r] =
      let c := m - h
      let b := h * k
      let u := c * (c - 1)
      let v := b * c + c * h * l
      let w := b * (h - 1) * l
      [u * (c - 2), v * (c - 1) + u * h * r, w * c + v * (h - 1) * r, w * (h - 2) * r] := by
  have h2 : deeperPinweights m h [k, l, r] =
      deeperPinweightsGo m h 2 [(m - h) * (m - h - 1), h * k * (m - h) + (m - h) * h * l, h * k * (h - 1) * l] [r] := by
    have h1 : deeperPinweights m h [k, l, r] = deeperPinweightsGo m h 1 [m - h, h * k] [l, r] := by
      simp [deeperPinweights, deeperPinweightsGo, List.range_succ, List.getD]
      cases h <;> simp
    rw [h1]
    simp [deeperPinweightsGo, List.range_succ, List.getD, cold, hot, factor]
    cases h <;> simp
  rw [h2]
  simp [deeperPinweightsGo, List.range_succ, List.getD, cold, hot, factor]
  intro h0; simp [h0]

/-- Pure function of `(m, h)` — WHNF-cached across overlapping `(q, d)` pairs with the same `m = q - d`! -/
structure PinRow where
  aPin : Nat
  p44h : Nat
  p2 : Nat
  prEarly : PinPrices

def mkPinRow (m h : Nat) : PinRow :=
  bindN (Nat.sub m h) fun c =>
  bindN (Nat.sub c 1) fun c1 =>
  bindN (Nat.sub h 1) fun h1 =>
  bindN (Nat.mul h 4) fun b =>
  bindN (Nat.mul c c1) fun u =>
  bindN (Nat.mul b c) fun bc =>
  bindN (Nat.mul c h) fun ch =>
  bindN (Nat.add bc (Nat.mul ch 4)) fun v44 =>
  bindN (Nat.add bc (Nat.mul ch 8)) fun v48 =>
  bindN (Nat.mul (Nat.mul b h1) 4) fun w44 =>
  bindN (Nat.mul (Nat.mul b h1) 8) fun w48 =>
  bindN (fdivCeil (Nat.mul (Nat.add c b) Q192) 2040) fun aPin =>
  bindN (fdivCeil (Nat.mul (Nat.add (Nat.add u v44) w44) Q192) 4161600) fun p44 =>
  bindN (fdivCeil (Nat.mul (Nat.add (Nat.add u v48) w48) Q192) 4161600) fun p48 =>
  let c2 := Nat.sub c 2
  let h2 := Nat.sub h 2
  let s444 := Nat.add (Nat.add (Nat.add (Nat.mul u c2) (Nat.add (Nat.mul v44 c1) (Nat.mul (Nat.mul u h) 4)))
    (Nat.add (Nat.mul w44 c) (Nat.mul (Nat.mul v44 h1) 4))) (Nat.mul (Nat.mul w44 h2) 4)
  let s448 := Nat.add (Nat.add (Nat.add (Nat.mul u c2) (Nat.add (Nat.mul v44 c1) (Nat.mul (Nat.mul u h) 8)))
    (Nat.add (Nat.mul w44 c) (Nat.mul (Nat.mul v44 h1) 8))) (Nat.mul (Nat.mul w44 h2) 8)
  ⟨aPin, div2 p44, Nat.add p44 p48,
   ⟨p48, fdivCeil (Nat.mul s444 Q192) 8489664000, fdivCeil (Nat.mul s448 Q192) 8489664000⟩⟩

private theorem bindN_let {α : Type} {v : Nat} {f : Nat → α} {P : α → Prop}
    (h : let x := v; P (f x)) : P (bindN v f) := by
  rw [bindN_eq]; exact h

private theorem bindN_eq_lhs {α : Type} {v : Nat} {f : Nat → α} {rhs : α}
    (h : let x := v; f x = rhs) : bindN v f = rhs := by
  rw [bindN_eq]; exact h

private def PinRowSpec (m h : Nat) (pr : PinRow) : Prop :=
  pr.aPin = fdivCeil (Nat.mul (Nat.add m (Nat.mul 3 h)) Q192) 2040 ∧
  pr.aPin = deeperPins m h [4] ∧
  pr.p44h = fdivCeil (deeperPins m h [4, 4]) 2 ∧
  pr.p2 = Nat.add (deeperPins m h [4, 4]) (deeperPins m h [4, 8]) ∧
  pr.prEarly = ⟨deeperPins m h [4, 8], deeperPins m h [4, 4, 4], deeperPins m h [4, 4, 8]⟩

private theorem mkPinRow_spec_aux (m h : Nat) (hm : h ≤ m) :
    PinRowSpec m h (mkPinRow m h) := by
  unfold mkPinRow
  repeat (apply bindN_let (P := PinRowSpec m h); intro _)
  rename_i c c1 h1 b u bc ch v44 v48 w44 w48 aPin p44 p48
  unfold PinRowSpec
  dsimp only
  have hcb : Nat.add c b = Nat.add m (Nat.mul 3 h) := by
    change (m - h) + h * 4 = m + 3 * h; omega
  have hp1 : aPin = deeperPins m h [4] := by
    unfold deeperPins; rw [pw1]; dsimp only [aPin, c, b]; rw [fdivCeil_eq]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, List.length_cons, List.length_nil, Nat.pow_one]
    exact congrArg (fun s => divCeil (s * Q192) 2040) rfl
  have hsq : (2040 : Nat) ^ 2 = 4161600 := by decide
  have hcu : (2040 : Nat) ^ 3 = 8489664000 := by decide
  have hp44 : p44 = deeperPins m h [4, 4] := by
    unfold deeperPins; rw [pw2]; dsimp only [p44, u, v44, w44, bc, ch, b, c, c1, h1]; rw [fdivCeil_eq]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, List.length_cons, List.length_nil]
    rw [hsq]; exact congrArg (fun s => divCeil (s * Q192) 4161600) rfl
  have hp48 : p48 = deeperPins m h [4, 8] := by
    unfold deeperPins; rw [pw2]; dsimp only [p48, u, v48, w48, bc, ch, b, c, c1, h1]; rw [fdivCeil_eq]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, List.length_cons, List.length_nil]
    rw [hsq]; exact congrArg (fun s => divCeil (s * Q192) 4161600) rfl
  have hp444 : fdivCeil (Nat.mul (Nat.add (Nat.add (Nat.add (Nat.mul u (Nat.sub c 2))
      (Nat.add (Nat.mul v44 c1) (Nat.mul (Nat.mul u h) 4)))
      (Nat.add (Nat.mul w44 c) (Nat.mul (Nat.mul v44 h1) 4))) (Nat.mul (Nat.mul w44 (Nat.sub h 2)) 4)) Q192) 8489664000 =
      deeperPins m h [4, 4, 4] := by
    unfold deeperPins; rw [pw3]; dsimp only; dsimp only [u, v44, w44, bc, ch, b, c, c1, h1]; rw [fdivCeil_eq]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, List.length_cons, List.length_nil]
    rw [hcu]; exact congrArg (fun s => divCeil (s * Q192) 8489664000) rfl
  have hp448 : fdivCeil (Nat.mul (Nat.add (Nat.add (Nat.add (Nat.mul u (Nat.sub c 2))
      (Nat.add (Nat.mul v44 c1) (Nat.mul (Nat.mul u h) 8)))
      (Nat.add (Nat.mul w44 c) (Nat.mul (Nat.mul v44 h1) 8))) (Nat.mul (Nat.mul w44 (Nat.sub h 2)) 8)) Q192) 8489664000 =
      deeperPins m h [4, 4, 8] := by
    unfold deeperPins; rw [pw3]; dsimp only; dsimp only [u, v44, w44, bc, ch, b, c, c1, h1]; rw [fdivCeil_eq]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, List.length_cons, List.length_nil]
    rw [hcu]; exact congrArg (fun s => divCeil (s * Q192) 8489664000) rfl
  refine ⟨?_, hp1, ?_, ?_, ?_⟩
  · dsimp only [aPin]; rw [hcb]
  · rw [div2_eq, ← fdivCeil_eq, hp44]
  · rw [hp44, hp48]
  · rw [hp48, hp444, hp448]

theorem mkPinRow_spec (m h : Nat) (hm : h ≤ m) :
    let pr := mkPinRow m h
    pr.aPin = fdivCeil (Nat.mul (Nat.add m (Nat.mul 3 h)) Q192) 2040 ∧
    pr.aPin = deeperPins m h [4] ∧
    pr.p44h = fdivCeil (deeperPins m h [4, 4]) 2 ∧
    pr.p2 = Nat.add (deeperPins m h [4, 4]) (deeperPins m h [4, 8]) ∧
    pr.prEarly = ⟨deeperPins m h [4, 8], deeperPins m h [4, 4, 4], deeperPins m h [4, 4, 8]⟩ :=
  mkPinRow_spec_aux m h hm

/-- Single-date SWAR needs (NO `buildDeepContext`, NO 28-date table!).
    Keyed on `(q, e)` so `rawNeeds q (e+1)` is automatically shared between `e`'s `extraNeed` and `e+1`'s `need`! -/
def rawNeeds (q e mask64 : Nat) (c64 c128 c256 : List (Nat × Nat)) : Nat × Nat × Nat :=
  let h := Nat.sub 28 e
  let (v0, alpha, wp) := packWeights64 q h
  bindN (fastNeedQSwar q 64 v0 alpha wp mask64 c64) fun k64 =>
  bindN (fastNeedQSwar q 128 v0 alpha wp mask64 c128) fun k128 =>
  bindN (fastNeedQSwar q 256 v0 alpha wp mask64 c256) fun k256 =>
  (k64, k128, k256)

private theorem rawNeeds_val (q e : Nat) :
    rawNeeds q e (Nat.sub (Nat.shiftLeft 1 64) 1) (packCaps64 q 64) (packCaps64 q 128) (packCaps64 q 256) =
    (twosideNeed (28 - e) q q 64, twosideNeed (28 - e) q q 128, twosideNeed (28 - e) q q 256) := by
  unfold rawNeeds
  change (let (v0, alpha, wp) := packWeights64 q (28 - e);
    bindN (fastNeedQSwar q 64 v0 alpha wp (Nat.sub (Nat.shiftLeft 1 64) 1) (packCaps64 q 64)) fun k64 =>
    bindN (fastNeedQSwar q 128 v0 alpha wp (Nat.sub (Nat.shiftLeft 1 64) 1) (packCaps64 q 128)) fun k128 =>
    bindN (fastNeedQSwar q 256 v0 alpha wp (Nat.sub (Nat.shiftLeft 1 64) 1) (packCaps64 q 256)) fun k256 =>
    (k64, k128, k256)) = _
  rcases hpw : packWeights64 q (28 - e) with ⟨v0, alpha, wp⟩
  dsimp only
  have h64 := @fastNeedQSwar_eq q (28 - e) 64 (by decide)
  have h128 := @fastNeedQSwar_eq q (28 - e) 128 (by decide)
  have h256 := @fastNeedQSwar_eq q (28 - e) 256 (by decide)
  rw [hpw] at h64 h128 h256
  dsimp only at h64 h128 h256
  rw [bindN_eq, bindN_eq, bindN_eq, h64, h128, h256]

theorem rawNeeds_spec {q e : Nat} (he : e < 28) :
    let m64 := Nat.sub (Nat.shiftLeft 1 64) 1
    let r := rawNeeds q e m64 (packCaps64 q 64) (packCaps64 q 128) (packCaps64 q 256)
    r.1 = (buildDeepContext q).needForSec e .I ∧
    r.1 = (buildDeepContext q).needForSec e .P ∧
    r.1 = (buildDeepContext q).needForSec e .S ∧
    r.2.1 = (buildDeepContext q).needForSec e .R ∧
    r.2.1 = (buildDeepContext q).needForSec e .L ∧
    r.2.1 = (buildDeepContext q).needForSec e .M ∧
    r.2.2 = (buildDeepContext q).needForSec e .N := by
  dsimp only
  rw [rawNeeds_val q e]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [DeepContext.needForSec_eq he .I, shareNeed_eq]; rfl
  · rw [DeepContext.needForSec_eq he .P, shareNeed_eq]; rfl
  · rw [DeepContext.needForSec_eq he .S, shareNeed_eq]; rfl
  · rw [DeepContext.needForSec_eq he .R, shareNeed_eq]; rfl
  · rw [DeepContext.needForSec_eq he .L, shareNeed_eq]; rfl
  · rw [DeepContext.needForSec_eq he .M, shareNeed_eq]; rfl
  · rw [DeepContext.needForSec_eq he .N, shareNeed_eq]; rfl

theorem rawNeeds_extra_spec {q e : Nat} (he : e ≤ 26) :
    let m64 := Nat.sub (Nat.shiftLeft 1 64) 1
    let r := rawNeeds q (Nat.add e 1) m64 (packCaps64 q 64) (packCaps64 q 128) (packCaps64 q 256)
    r.2.1 = (buildDeepContext q).extraNeedForSec e .I ∧
    r.2.1 = (buildDeepContext q).extraNeedForSec e .P ∧
    r.2.2 = (buildDeepContext q).extraNeedForSec e .L ∧
    r.2.2 = (buildDeepContext q).extraNeedForSec e .M := by
  dsimp only
  rw [rawNeeds_val q (Nat.add e 1)]
  dsimp only
  have hsub : 28 - Nat.add e 1 = 27 - e := by change 28 - (e + 1) = 27 - e; omega
  rw [hsub]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [DeepContext.extraNeedForSec_eq he .I]; rfl
  · rw [DeepContext.extraNeedForSec_eq he .P]; rfl
  · rw [DeepContext.extraNeedForSec_eq he .L]; rfl
  · rw [DeepContext.extraNeedForSec_eq he .M]; rfl

structure DayNeeds where
  k64 : Nat
  k128 : Nat
  k256 : Nat
  kNc : Nat
  ek128 : Nat
  ek256 : Nat
  hasExtra : Bool

def mkDayNeeds (q e mask64 : Nat) (c64 c128 c256 : List (Nat × Nat)) (qLe35 : Bool) : DayNeeds :=
  match Nat.blt e 28 with
  | false => ⟨0, 0, 0, 0, 0, 0, false⟩
  | true =>
    let r := rawNeeds q e mask64 c64 c128 c256
    bindN (Nat.sub r.2.2 1018) fun kNc =>
    match qLe35 && Nat.ble e 26 with
    | false => ⟨r.1, r.2.1, r.2.2, kNc, 0, 0, false⟩
    | true =>
      bindN (Nat.add e 1) fun e1 =>
      let rx := rawNeeds q e1 mask64 c64 c128 c256
      ⟨r.1, r.2.1, r.2.2, kNc, rx.2.1, rx.2.2, true⟩

/-- Closed-form `quadV3`: shares `deep .L` across `.L`/`.M`, shares `raw .L` directly with `r0`'s `.M`,
    shares `raw .N`, `raw .S`, `deep .I` across `r6/r0/r1`, skips `r0/r1` whenever `q > 35 ∨ e > 26`,
    binds ALL `deep`/`aux` args with `bindN`, and uses `divQ192`/`div2Q192` bit-shifts! -/
def quadV3Body (dn : DayNeeds) (m h m1 m2 h1 h2 c w4 w8 pins4 : Nat) : Nat × Nat × Nat × Nat :=
  let aR := cost1 c w4 (AggregatePrefix.deep m1 h .R dn.k128) (AggregatePrefix.deep m1 h1 .R dn.k128)
  let aN := AggregatePrefix.deep m h .N dn.k256
  bindN (Nat.add aR aN) fun pRN =>
  bindN (match Nat.beq c 0 with | true => 0 | false => AggregatePrefix.deep m1 h .L dn.k128) fun dl0 =>
  bindN (match Nat.beq h 0 with | true => 0 | false => AggregatePrefix.deep m1 h1 .L dn.k128) fun dl1 =>
  bindN (match Nat.beq c 0 with | true => 0 | false => AggregatePrefix.deep m1 h .I dn.k64) fun dp0 =>
  bindN (match Nat.beq h 0 with | true => 0 | false => AggregatePrefix.deep m1 h1 .I dn.k64) fun dp1 =>
  bindN (match Nat.beq c 0 with | true => 0 | false => AggregatePrefix.deep m1 h .N dn.kNc) fun ns0 =>
  bindN (match Nat.beq h 0 with | true => 0 | false => AggregatePrefix.deep m1 h1 .N dn.kNc) fun ns1 =>
  bindN (match Nat.beq c 0 with | true => 0 | false => AggregatePrefix.deep m1 h .S dn.k64) fun ds0 =>
  bindN (match Nat.beq h 0 with | true => 0 | false => AggregatePrefix.deep m1 h1 .S dn.k64) fun ds1 =>
  let aM6 := cost1 c w8 dl0 dl1
  let none6_0 := match Nat.beq c 0 with | true => 0 | false => fmin ns0 (divQ192 (Nat.mul dp0 ds0))
  let none6_1 := match Nat.beq h 0 with | true => 0 | false => fmin ns1 (divQ192 (Nat.mul dp1 ds1))
  bindN (Nat.add (Nat.add pRN aM6) (cost1 c w8 none6_0 none6_1)) fun r6 =>
  let w0 := Nat.mul c (Nat.sub c 1)
  let ch := Nat.mul c h
  let w1_44 := Nat.add (Nat.mul w4 c) (Nat.mul ch 4)
  let w2_44 := Nat.mul (Nat.mul w4 h1) 4
  let w1_48 := Nat.add (Nat.mul w4 c) (Nat.mul ch 8)
  let w2_48 := Nat.mul (Nat.mul w4 h1) 8
  let b1 := Nat.beq c 0 || Nat.beq h 0
  let b2 := Nat.ble h 1
  match dn.hasExtra with
  | false =>
    bindN (cost1 c w4 dl0 dl1) fun u6 =>
    bindN (if Nat.beq w0 0 then 0 else AggregatePrefix.deep m2 h .I dn.k64) fun i0 =>
    bindN (if b1 then 0 else AggregatePrefix.deep m2 h1 .I dn.k64) fun i1 =>
    bindN (if b2 then 0 else AggregatePrefix.deep m2 h2 .I dn.k64) fun i2 =>
    bindN (Nat.add (cost2 w0 w1_44 w2_44 i0 i1 i2) (cost2 w0 w1_48 w2_48 i0 i1 i2)) fun v6 =>
    bindN (fmin (Nat.add (Nat.add (div2 pins4) pins4) (AggregatePrefix.deep m h .I dn.k64)) Q192) fun inward =>
    let alt0 := Nat.add (Nat.add (divQ192 (Nat.mul r6 inward)) u6) v6
    let alt1 := Nat.add (div2Q192 (Nat.add (Nat.mul r6 (Nat.add Q192 inward)) (Nat.mul Q192 u6))) v6
    (Nat.add r6 u6, v6, alt0, alt1)
  | true =>
    bindN (match Nat.beq c 0 with | true => 0 | false => fmin dl0 (AggregatePrefix.aux m1 h .L dn.ek256)) fun u0 =>
    bindN (match Nat.beq h 0 with | true => 0 | false => fmin dl1 (AggregatePrefix.aux m1 h1 .L dn.ek256)) fun u1 =>
    bindN (cost1 c w4 u0 u1) fun u6 =>
    bindN (if Nat.beq w0 0 then 0 else fmin (AggregatePrefix.deep m2 h .I dn.k64) (AggregatePrefix.aux m2 h .I dn.ek128)) fun i0 =>
    bindN (if b1 then 0 else fmin (AggregatePrefix.deep m2 h1 .I dn.k64) (AggregatePrefix.aux m2 h1 .I dn.ek128)) fun i1 =>
    bindN (if b2 then 0 else fmin (AggregatePrefix.deep m2 h2 .I dn.k64) (AggregatePrefix.aux m2 h2 .I dn.ek128)) fun i2 =>
    bindN (Nat.add (cost2 w0 w1_44 w2_44 i0 i1 i2) (cost2 w0 w1_48 w2_48 i0 i1 i2)) fun v6 =>
    bindN (fmin (Nat.add (Nat.add (div2 pins4) pins4) (fmin (AggregatePrefix.deep m h .I dn.k64) (AggregatePrefix.aux m h .I dn.ek128))) Q192) fun inward =>
    -- r0: `.M` with first=0 has omitCnt=0, identical to `u0, u1`!
    let p0_0 := match Nat.beq c 0 with | true => 0 | false => fmin ns0 (divQ192 (Nat.mul (fmin dp0 (AggregatePrefix.aux m1 h .I dn.ek128)) ds0))
    let p0_1 := match Nat.beq h 0 with | true => 0 | false => fmin ns1 (divQ192 (Nat.mul (fmin dp1 (AggregatePrefix.aux m1 h1 .I dn.ek128)) ds1))
    bindN (Nat.add (Nat.add pRN (cost1 c w8 u0 u1)) (cost1 c w8 p0_0 p0_1)) fun r0 =>
    -- r1: `.M` and `.P` with first=1 have omitCnt=1 (`ek - 16`)
    bindN (Nat.sub dn.ek256 16) fun ek256_1 =>
    bindN (Nat.sub dn.ek128 16) fun ek128_1 =>
    let m1_0 := match Nat.beq c 0 with | true => 0 | false => fmin dl0 (AggregatePrefix.aux m1 h .L ek256_1)
    let m1_1 := match Nat.beq h 0 with | true => 0 | false => fmin dl1 (AggregatePrefix.aux m1 h1 .L ek256_1)
    let p1_0 := match Nat.beq c 0 with | true => 0 | false => fmin ns0 (divQ192 (Nat.mul (fmin dp0 (AggregatePrefix.aux m1 h .I ek128_1)) ds0))
    let p1_1 := match Nat.beq h 0 with | true => 0 | false => fmin ns1 (divQ192 (Nat.mul (fmin dp1 (AggregatePrefix.aux m1 h1 .I ek128_1)) ds1))
    bindN (Nat.add (Nat.add pRN (cost1 c w8 m1_0 m1_1)) (cost1 c w8 p1_0 p1_1)) fun r1 =>
    let alt0 := Nat.add (Nat.add (divQ192 (Nat.mul r0 inward)) u6) v6
    let alt1 := Nat.add (div2Q192 (Nat.add (Nat.mul r1 (Nat.add Q192 inward)) (Nat.mul Q192 u6))) v6
    (Nat.add r6 u6, v6, alt0, alt1)

def quadV3 (dn : DayNeeds) (m h pins4 : Nat) : Nat × Nat × Nat × Nat :=
  bindN (Nat.sub m h) fun c =>
  bindN (Nat.sub m 1) fun m1 =>
  bindN (Nat.sub m 2) fun m2 =>
  bindN (Nat.sub h 1) fun h1 =>
  bindN (Nat.sub h 2) fun h2 =>
  bindN (Nat.mul h 4) fun w4 =>
  bindN (Nat.mul h 8) fun w8 =>
  quadV3Body dn m h m1 m2 h1 h2 c w4 w8 pins4

private theorem rawAt_no_extra (dc : DeepContext) (e m h : Nat) (sec : Sector) (n : Nat)
    (center : Bool) (first used : Nat)
    (hno : extraExceptions sec first = none ∨ e > 26 ∨ dc.q > 35 ∨ center = true) :
    AggregatePrefix.raw dc e m h sec n center first used =
    AggregatePrefix.deep (Nat.sub m n) (Nat.sub h used) sec.code
      (Nat.sub (dc.needForSec e sec) (if center then 8 * 128 - 6 else 0)) := by
  unfold AggregatePrefix.raw AggregatePrefix.rawAt
  rcases hno with h1 | h2 | h3 | h4
  · rw [h1]
  · cases extraExceptions sec first with
    | none => rfl
    | some _ => dsimp only; rw [if_pos (Or.inl h2)]
  · cases extraExceptions sec first with
    | none => rfl
    | some _ => dsimp only; rw [if_pos (Or.inr (Or.inl h3))]
  · cases extraExceptions sec first with
    | none => rfl
    | some _ => dsimp only; rw [if_pos (Or.inr (Or.inr (Or.inr h4)))]

private theorem rawAt_with_extra (dc : DeepContext) (e m h : Nat) (sec : Sector) (n : Nat)
    (first used omitCnt : Nat) (he : e ≤ 26) (hq : dc.q ≤ 35) (ho : omitCnt < dc.q)
    (hex : extraExceptions sec first = some omitCnt) :
    AggregatePrefix.raw dc e m h sec n false first used =
    fmin (AggregatePrefix.deep (Nat.sub m n) (Nat.sub h used) sec.code (dc.needForSec e sec))
      (AggregatePrefix.aux (Nat.sub m n) (Nat.sub h used) sec.code
        (Nat.sub (dc.extraNeedForSec e sec) (Nat.mul 16 omitCnt))) := by
  unfold AggregatePrefix.raw AggregatePrefix.rawAt
  rw [hex]
  have hcond : ¬ (e > 26 ∨ dc.q > 35 ∨ omitCnt ≥ dc.q ∨ false = true) := by
    simp only [Bool.false_eq_true, or_false]; omega
  dsimp only; rw [if_neg hcond]; simp

private theorem quad_tail_noExtra (q r6 u6 v6 inward r0 r1 : Nat)
    (h0 : Nat.ble q 35 = true → r0 = r6) (h1 : Nat.ble q 35 = true → r1 = r6) :
    (Nat.add r6 u6, v6,
     Nat.add (Nat.add (divQ192 (Nat.mul r6 inward)) u6) v6,
     Nat.add (div2Q192 (Nat.add (Nat.mul r6 (Nat.add Q192 inward)) (Nat.mul Q192 u6))) v6) =
    (let xs :=
      match Nat.ble q 35 with
      | false =>
        [Nat.add r6 u6, v6,
         Nat.add (Nat.add (fdivCeil (Nat.mul r6 inward) Q192) u6) v6,
         Nat.add (fdivCeil (Nat.add (Nat.mul r6 (Nat.add Q192 inward)) (Nat.mul Q192 u6)) (Nat.mul 2 Q192)) v6]
      | true =>
        bindN r0 fun r0 => bindN r1 fun r1 =>
        [Nat.add r6 u6, v6,
         Nat.add (Nat.add (fdivCeil (Nat.mul r0 inward) Q192) u6) v6,
         Nat.add (fdivCeil (Nat.add (Nat.mul r1 (Nat.add Q192 inward)) (Nat.mul Q192 u6)) (Nat.mul 2 Q192)) v6]
     (xs.getD 0 0, xs.getD 1 0, xs.getD 2 0, xs.getD 3 0)) := by
  have hd1 : ∀ a, divQ192 a = fdivCeil a Q192 := fun a => by rw [divQ192_eq, fdivCeil_eq]
  have hd2 : ∀ a, div2Q192 a = fdivCeil a (Nat.mul 2 Q192) := fun a => by rw [div2Q192_eq, fdivCeil_eq]; rfl
  cases hq : Nat.ble q 35 with
  | false =>
    dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [hd1, hd2]
  | true =>
    rw [bindN_eq, bindN_eq, h0 hq, h1 hq]
    dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [hd1, hd2]

private theorem quad_tail_withExtra (q r6 u6 v6 inward r0 r1 : Nat)
    (hq : Nat.ble q 35 = true) :
    (Nat.add r6 u6, v6,
     Nat.add (Nat.add (divQ192 (Nat.mul r0 inward)) u6) v6,
     Nat.add (div2Q192 (Nat.add (Nat.mul r1 (Nat.add Q192 inward)) (Nat.mul Q192 u6))) v6) =
    (let xs :=
      match Nat.ble q 35 with
      | false =>
        [Nat.add r6 u6, v6,
         Nat.add (Nat.add (fdivCeil (Nat.mul r6 inward) Q192) u6) v6,
         Nat.add (fdivCeil (Nat.add (Nat.mul r6 (Nat.add Q192 inward)) (Nat.mul Q192 u6)) (Nat.mul 2 Q192)) v6]
      | true =>
        bindN r0 fun r0 => bindN r1 fun r1 =>
        [Nat.add r6 u6, v6,
         Nat.add (Nat.add (fdivCeil (Nat.mul r0 inward) Q192) u6) v6,
         Nat.add (fdivCeil (Nat.add (Nat.mul r1 (Nat.add Q192 inward)) (Nat.mul Q192 u6)) (Nat.mul 2 Q192)) v6]
     (xs.getD 0 0, xs.getD 1 0, xs.getD 2 0, xs.getD 3 0)) := by
  have hd1 : ∀ a, divQ192 a = fdivCeil a Q192 := fun a => by rw [divQ192_eq, fdivCeil_eq]
  have hd2 : ∀ a, div2Q192 a = fdivCeil a (Nat.mul 2 Q192) := fun a => by rw [div2Q192_eq, fdivCeil_eq]; rfl
  rw [hq, bindN_eq, bindN_eq]
  dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [hd1, hd2]

private theorem quadV3_noExtra_aux (dc : DeepContext) (e m h k64 k128 k256 : Nat)
    (_he : e < 28) (hm : h ≤ m) (hno : e > 26 ∨ dc.q > 35)
    (hI : k64 = dc.needForSec e .I) (hP : k64 = dc.needForSec e .P) (hS : k64 = dc.needForSec e .S)
    (hR : k128 = dc.needForSec e .R) (hL : k128 = dc.needForSec e .L) (hM : k128 = dc.needForSec e .M)
    (hN : k256 = dc.needForSec e .N) :
    let xs := AggregatePrefix.quad dc.q (AggregatePrefix.raw dc) e m h (mkPinCache m h)
    quadV3 ⟨k64, k128, k256, Nat.sub k256 1018, 0, 0, false⟩ m h (deeperPins m h [4]) =
      (xs.getD 0 0, xs.getD 1 0, xs.getD 2 0, xs.getD 3 0) := by
  have hno' : ∀ sec n first u, AggregatePrefix.raw dc e m h sec n false first u =
      AggregatePrefix.deep (Nat.sub m n) (Nat.sub h u) sec.code (dc.needForSec e sec) := fun sec n first u => by
    rcases hno with h26 | h35
    · rw [rawAt_no_extra _ _ _ _ _ _ _ _ _ (Or.inr (Or.inl h26))]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
    · rw [rawAt_no_extra _ _ _ _ _ _ _ _ _ (Or.inr (Or.inr (Or.inl h35)))]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
  have hrN1 : ∀ f u, AggregatePrefix.raw dc e m h .N 1 true f u =
      AggregatePrefix.deep (Nat.sub m 1) (Nat.sub h u) .N (Nat.sub k256 1018) := fun f u => by
    rw [rawAt_no_extra _ _ _ _ _ _ _ _ _ (Or.inl rfl), hN]; rfl
  have hpc : mkPinCache m h =
      ⟨[m - h, h * 4], [m - h, h * 8],
       [(m - h) * (m - h - 1), h * 4 * (m - h) + (m - h) * h * 4, h * 4 * (h - 1) * 4],
       [(m - h) * (m - h - 1), h * 4 * (m - h) + (m - h) * h * 8, h * 4 * (h - 1) * 8],
       deeperPins m h [4]⟩ := by
    unfold mkPinCache; rw [pw1, pw1, pw2, pw2]
  have hbeq_h4 : Nat.beq (Nat.mul h 4) 0 = Nat.beq h 0 := by cases h <;> rfl
  have hbeq_h8 : Nat.beq (Nat.mul h 8) 0 = Nat.beq h 0 := by cases h <;> rfl
  have hb0 : ∀ (w : Nat), Nat.beq w 0 = true → w = 0 := fun _ hw => Nat.eq_of_beq_eq_true hw
  have hb1_44 : (Nat.beq (Nat.sub m h) 0 || Nat.beq h 0) = true →
      Nat.add (Nat.mul (Nat.mul h 4) (Nat.sub m h)) (Nat.mul (Nat.mul (Nat.sub m h) h) 4) = 0 := by
    intro h'; simp only [Bool.or_eq_true] at h'
    change h * 4 * (m - h) + (m - h) * h * 4 = 0
    rcases h' with hc | hh'
    · rw [show m - h = 0 from Nat.eq_of_beq_eq_true hc]; simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
    · rw [Nat.eq_of_beq_eq_true hh']; simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
  have hb1_48 : (Nat.beq (Nat.sub m h) 0 || Nat.beq h 0) = true →
      Nat.add (Nat.mul (Nat.mul h 4) (Nat.sub m h)) (Nat.mul (Nat.mul (Nat.sub m h) h) 8) = 0 := by
    intro h'; simp only [Bool.or_eq_true] at h'
    change h * 4 * (m - h) + (m - h) * h * 8 = 0
    rcases h' with hc | hh'
    · rw [show m - h = 0 from Nat.eq_of_beq_eq_true hc]; simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
    · rw [Nat.eq_of_beq_eq_true hh']; simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
  have hb2_44 : Nat.ble h 1 = true → Nat.mul (Nat.mul (Nat.mul h 4) (Nat.sub h 1)) 4 = 0 := by
    intro hh'; have hle : h ≤ 1 := Nat.ble_eq.mp hh'
    change h * 4 * (h - 1) * 4 = 0; rw [show h - 1 = 0 by omega]; simp only [Nat.mul_zero, Nat.zero_mul]
  have hb2_48 : Nat.ble h 1 = true → Nat.mul (Nat.mul (Nat.mul h 4) (Nat.sub h 1)) 8 = 0 := by
    intro hh'; have hle : h ≤ 1 := Nat.ble_eq.mp hh'
    change h * 4 * (h - 1) * 8 = 0; rw [show h - 1 = 0 by omega]; simp only [Nat.mul_zero, Nat.zero_mul]
  have hstep3 : ∀ (b : Bool) (a x z : Nat),
      (match b with | true => 0 | false => fmin (match b with | true => 0 | false => a) (divQ192 (Nat.mul (match b with | true => 0 | false => x) (match b with | true => 0 | false => z)))) =
      (match b with | true => 0 | false => fmin a (divQ192 (Nat.mul x z))) := by intro b _ _ _; cases b <;> rfl
  dsimp only
  unfold quadV3 quadV3Body
  repeat (apply bindN_eq_lhs; intro _)
  rename_i c m1 m2 h1 h2 w4 w8 pRN dl0 dl1 dp0 dp1 ns0 ns1 ds0 ds1 r6 u6 i0 i1 i2 v6 inward
  have hpRN : pRN = Nat.add (AggregatePrefix.paySome (AggregatePrefix.raw dc) e m h 1 6 [m - h, h * 4] .R)
      (AggregatePrefix.paySome (AggregatePrefix.raw dc) e m h 0 6 [1] .N) := by
    rw [paySome1_eq, paySome0_eq, hno', hno', hno', ← hR, ← hN]; rfl
  have hr6 : r6 = Nat.add (Nat.add pRN (AggregatePrefix.paySome (AggregatePrefix.raw dc) e m h 1 6 [m - h, h * 8] .M))
      (AggregatePrefix.payNone (AggregatePrefix.raw dc) e m h 1 6 [m - h, h * 8]) := by
    rw [paySome1_eq, payNone1_eq]
    dsimp only [r6, dl0, dl1, dp0, dp1, ns0, ns1, ds0, ds1, c, m1, h1, w8]
    rw [hstep3, hstep3, ← hbeq_h8, cost1_guard, cost1_guard, hno', hno', hno', hno', hno', hno', hrN1, hrN1, ← hM, ← hP, ← hS]; rfl
  have hu6 : u6 = AggregatePrefix.paySome (AggregatePrefix.raw dc) e m h 1 6 [m - h, h * 4] .L := by
    rw [paySome1_eq]; dsimp only [u6, dl0, dl1, c, m1, h1, w4]
    rw [← hbeq_h4, cost1_guard, hno', hno', ← hL]; rfl
  have hv6 : v6 = Nat.add (AggregatePrefix.paySome (AggregatePrefix.raw dc) e m h 2 6 [(m - h) * (m - h - 1), h * 4 * (m - h) + (m - h) * h * 4, h * 4 * (h - 1) * 4] .I)
      (AggregatePrefix.paySome (AggregatePrefix.raw dc) e m h 2 6 [(m - h) * (m - h - 1), h * 4 * (m - h) + (m - h) * h * 8, h * 4 * (h - 1) * 8] .I) := by
    rw [paySome2_eq, paySome2_eq]
    dsimp only [v6, i0, i1, i2, c, m2, h1, h2, w4]
    rw [cost2_guard _ _ _ _ _ _ _ _ _ (hb0 _) hb1_44 hb2_44,
        cost2_guard _ _ _ _ _ _ _ _ _ (hb0 _) hb1_48 hb2_48,
        hno', hno', hno', ← hI]; rfl
  have hin : inward = fmin (Nat.add (Nat.add (fdivCeil (deeperPins m h [4]) 2) (deeperPins m h [4]))
      (AggregatePrefix.raw dc e m h .I 0 false 6 0)) Q192 := by
    dsimp only [inward]; rw [div2_eq, ← fdivCeil_eq, hno', ← hI]; rfl
  unfold AggregatePrefix.quad
  rw [hpc]; dsimp only
  rw [← hpRN, ← hu6, ← hv6, ← hr6, bindN_eq, bindN_eq, bindN_eq, bindN_eq, bindN_eq, bindN_eq, ← hin]
  apply quad_tail_noExtra
  · intro _
    rw [hr6, paySome1_eq, paySome1_eq, payNone1_eq, payNone1_eq]
    rw [hno' .M 1 0 0, hno' .M 1 0 1, hno' .M 1 6 0, hno' .M 1 6 1,
        hno' .P 1 0 0, hno' .P 1 0 1, hno' .P 1 6 0, hno' .P 1 6 1,
        hno' .S 1 0 0, hno' .S 1 0 1, hno' .S 1 6 0, hno' .S 1 6 1,
        hrN1 0 0, hrN1 0 1, hrN1 6 0, hrN1 6 1]
  · intro _
    rw [hr6, paySome1_eq, paySome1_eq, payNone1_eq, payNone1_eq]
    rw [hno' .M 1 1 0, hno' .M 1 1 1, hno' .M 1 6 0, hno' .M 1 6 1,
        hno' .P 1 1 0, hno' .P 1 1 1, hno' .P 1 6 0, hno' .P 1 6 1,
        hno' .S 1 1 0, hno' .S 1 1 1, hno' .S 1 6 0, hno' .S 1 6 1,
        hrN1 1 0, hrN1 1 1, hrN1 6 0, hrN1 6 1]

private theorem quadV3_withExtra_aux (dc : DeepContext) (e m h k64 k128 k256 ek128 ek256 : Nat)
    (hq5 : 5 ≤ dc.q) (he26 : e ≤ 26) (hq35 : dc.q ≤ 35) (hm : h ≤ m)
    (hI : k64 = dc.needForSec e .I) (hP : k64 = dc.needForSec e .P) (hS : k64 = dc.needForSec e .S)
    (hR : k128 = dc.needForSec e .R) (hL : k128 = dc.needForSec e .L) (hM : k128 = dc.needForSec e .M)
    (hN : k256 = dc.needForSec e .N)
    (hxI : ek128 = dc.extraNeedForSec e .I) (hxP : ek128 = dc.extraNeedForSec e .P)
    (hxL : ek256 = dc.extraNeedForSec e .L) (hxM : ek256 = dc.extraNeedForSec e .M) :
    let xs := AggregatePrefix.quad dc.q (AggregatePrefix.raw dc) e m h (mkPinCache m h)
    quadV3 ⟨k64, k128, k256, Nat.sub k256 1018, ek128, ek256, true⟩ m h (deeperPins m h [4]) =
      (xs.getD 0 0, xs.getD 1 0, xs.getD 2 0, xs.getD 3 0) := by
  have hrR : ∀ u, AggregatePrefix.raw dc e m h .R 1 false 6 u =
      AggregatePrefix.deep (Nat.sub m 1) (Nat.sub h u) .R k128 := fun u => by
    rw [rawAt_no_extra _ _ _ _ _ _ _ _ _ (Or.inl rfl), hR]; simp only [Sector.code, Bool.false_eq_true, ↓reduceIte]; rfl
  have hrN0 : AggregatePrefix.raw dc e m h .N 0 false 6 0 =
      AggregatePrefix.deep m h .N k256 := by
    rw [rawAt_no_extra _ _ _ _ _ _ _ _ _ (Or.inl rfl), hN]; simp only [Sector.code, Bool.false_eq_true, ↓reduceIte]; rfl
  have hrN1 : ∀ f u, AggregatePrefix.raw dc e m h .N 1 true f u =
      AggregatePrefix.deep (Nat.sub m 1) (Nat.sub h u) .N (Nat.sub k256 1018) := fun f u => by
    rw [rawAt_no_extra _ _ _ _ _ _ _ _ _ (Or.inl rfl), hN]; rfl
  have hrS : ∀ f u, AggregatePrefix.raw dc e m h .S 1 false f u =
      AggregatePrefix.deep (Nat.sub m 1) (Nat.sub h u) .S k64 := fun f u => by
    rw [rawAt_no_extra _ _ _ _ _ _ _ _ _ (Or.inl rfl), hS]; simp only [Sector.code, Bool.false_eq_true, ↓reduceIte]; rfl
  have hrM6 : ∀ u, AggregatePrefix.raw dc e m h .M 1 false 6 u =
      AggregatePrefix.deep (Nat.sub m 1) (Nat.sub h u) .L k128 := fun u => by
    rw [rawAt_no_extra _ _ _ _ _ _ _ _ _ (Or.inl rfl), hM]; simp only [Sector.code, Bool.false_eq_true, ↓reduceIte]; rfl
  have hrP6 : ∀ u, AggregatePrefix.raw dc e m h .P 1 false 6 u =
      AggregatePrefix.deep (Nat.sub m 1) (Nat.sub h u) .I k64 := fun u => by
    rw [rawAt_no_extra _ _ _ _ _ _ _ _ _ (Or.inl rfl), hP]; simp only [Sector.code, Bool.false_eq_true, ↓reduceIte]; rfl
  have hrL6 : ∀ u, AggregatePrefix.raw dc e m h .L 1 false 6 u =
      fmin (AggregatePrefix.deep (Nat.sub m 1) (Nat.sub h u) .L k128) (AggregatePrefix.aux (Nat.sub m 1) (Nat.sub h u) .L ek256) := fun u => by
    rw [rawAt_with_extra _ _ _ _ _ _ _ _ 0 he26 hq35 (by omega) rfl, hL, hxL]; rfl
  have hrM0 : ∀ u, AggregatePrefix.raw dc e m h .M 1 false 0 u =
      fmin (AggregatePrefix.deep (Nat.sub m 1) (Nat.sub h u) .L k128) (AggregatePrefix.aux (Nat.sub m 1) (Nat.sub h u) .L ek256) := fun u => by
    rw [rawAt_with_extra _ _ _ _ _ _ _ _ 0 he26 hq35 (by omega) rfl, hM, hxM]; rfl
  have hrM1 : ∀ u, AggregatePrefix.raw dc e m h .M 1 false 1 u =
      fmin (AggregatePrefix.deep (Nat.sub m 1) (Nat.sub h u) .L k128) (AggregatePrefix.aux (Nat.sub m 1) (Nat.sub h u) .L (Nat.sub ek256 16)) := fun u => by
    rw [rawAt_with_extra _ _ _ _ _ _ _ _ 1 he26 hq35 (by omega) rfl, hM, hxM]; rfl
  have hrI2 : ∀ u, AggregatePrefix.raw dc e m h .I 2 false 6 u =
      fmin (AggregatePrefix.deep (Nat.sub m 2) (Nat.sub h u) .I k64) (AggregatePrefix.aux (Nat.sub m 2) (Nat.sub h u) .I ek128) := fun u => by
    rw [rawAt_with_extra _ _ _ _ _ _ _ _ 0 he26 hq35 (by omega) rfl, hI, hxI]; rfl
  have hrI0 : AggregatePrefix.raw dc e m h .I 0 false 6 0 =
      fmin (AggregatePrefix.deep m h .I k64) (AggregatePrefix.aux m h .I ek128) := by
    rw [rawAt_with_extra _ _ _ _ _ _ _ _ 0 he26 hq35 (by omega) rfl, hI, hxI]; rfl
  have hrP0 : ∀ u, AggregatePrefix.raw dc e m h .P 1 false 0 u =
      fmin (AggregatePrefix.deep (Nat.sub m 1) (Nat.sub h u) .I k64) (AggregatePrefix.aux (Nat.sub m 1) (Nat.sub h u) .I ek128) := fun u => by
    rw [rawAt_with_extra _ _ _ _ _ _ _ _ 0 he26 hq35 (by omega) rfl, hP, hxP]; rfl
  have hrP1 : ∀ u, AggregatePrefix.raw dc e m h .P 1 false 1 u =
      fmin (AggregatePrefix.deep (Nat.sub m 1) (Nat.sub h u) .I k64) (AggregatePrefix.aux (Nat.sub m 1) (Nat.sub h u) .I (Nat.sub ek128 16)) := fun u => by
    rw [rawAt_with_extra _ _ _ _ _ _ _ _ 1 he26 hq35 (by omega) rfl, hP, hxP]; rfl
  have hpc : mkPinCache m h =
      ⟨[m - h, h * 4], [m - h, h * 8],
       [(m - h) * (m - h - 1), h * 4 * (m - h) + (m - h) * h * 4, h * 4 * (h - 1) * 4],
       [(m - h) * (m - h - 1), h * 4 * (m - h) + (m - h) * h * 8, h * 4 * (h - 1) * 8],
       deeperPins m h [4]⟩ := by
    unfold mkPinCache; rw [pw1, pw1, pw2, pw2]
  have hbeq_h4 : Nat.beq (Nat.mul h 4) 0 = Nat.beq h 0 := by cases h <;> rfl
  have hbeq_h8 : Nat.beq (Nat.mul h 8) 0 = Nat.beq h 0 := by cases h <;> rfl
  have hb0 : ∀ (w : Nat), Nat.beq w 0 = true → w = 0 := fun _ hw => Nat.eq_of_beq_eq_true hw
  have hb1_44 : (Nat.beq (Nat.sub m h) 0 || Nat.beq h 0) = true →
      Nat.add (Nat.mul (Nat.mul h 4) (Nat.sub m h)) (Nat.mul (Nat.mul (Nat.sub m h) h) 4) = 0 := by
    intro h'; simp only [Bool.or_eq_true] at h'
    change h * 4 * (m - h) + (m - h) * h * 4 = 0
    rcases h' with hc | hh'
    · rw [show m - h = 0 from Nat.eq_of_beq_eq_true hc]; simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
    · rw [Nat.eq_of_beq_eq_true hh']; simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
  have hb1_48 : (Nat.beq (Nat.sub m h) 0 || Nat.beq h 0) = true →
      Nat.add (Nat.mul (Nat.mul h 4) (Nat.sub m h)) (Nat.mul (Nat.mul (Nat.sub m h) h) 8) = 0 := by
    intro h'; simp only [Bool.or_eq_true] at h'
    change h * 4 * (m - h) + (m - h) * h * 8 = 0
    rcases h' with hc | hh'
    · rw [show m - h = 0 from Nat.eq_of_beq_eq_true hc]; simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
    · rw [Nat.eq_of_beq_eq_true hh']; simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero]
  have hb2_44 : Nat.ble h 1 = true → Nat.mul (Nat.mul (Nat.mul h 4) (Nat.sub h 1)) 4 = 0 := by
    intro hh'; have hle : h ≤ 1 := Nat.ble_eq.mp hh'
    change h * 4 * (h - 1) * 4 = 0; rw [show h - 1 = 0 by omega]; simp only [Nat.mul_zero, Nat.zero_mul]
  have hb2_48 : Nat.ble h 1 = true → Nat.mul (Nat.mul (Nat.mul h 4) (Nat.sub h 1)) 8 = 0 := by
    intro hh'; have hle : h ≤ 1 := Nat.ble_eq.mp hh'
    change h * 4 * (h - 1) * 8 = 0; rw [show h - 1 = 0 by omega]; simp only [Nat.mul_zero, Nat.zero_mul]
  have hstep1 : ∀ (b : Bool) (x y : Nat),
      (match b with | true => 0 | false => fmin (match b with | true => 0 | false => x) y) =
      (match b with | true => 0 | false => fmin x y) := by intro b _ _; cases b <;> rfl
  have hstep2 : ∀ (b : Bool) (a x y z : Nat),
      (match b with | true => 0 | false => fmin (match b with | true => 0 | false => a) (divQ192 (Nat.mul (fmin (match b with | true => 0 | false => x) y) (match b with | true => 0 | false => z)))) =
      (match b with | true => 0 | false => fmin a (divQ192 (Nat.mul (fmin x y) z))) := by intro b _ _ _ _; cases b <;> rfl
  have hstep3 : ∀ (b : Bool) (a x z : Nat),
      (match b with | true => 0 | false => fmin (match b with | true => 0 | false => a) (divQ192 (Nat.mul (match b with | true => 0 | false => x) (match b with | true => 0 | false => z)))) =
      (match b with | true => 0 | false => fmin a (divQ192 (Nat.mul x z))) := by intro b _ _ _; cases b <;> rfl
  dsimp only
  unfold quadV3 quadV3Body
  repeat (apply bindN_eq_lhs; intro _)
  rename_i c m1 m2 h1 h2 w4 w8 pRN dl0 dl1 dp0 dp1 ns0 ns1 ds0 ds1 r6 u0 u1 u6 i0 i1 i2 v6 inward r0 ek256_1 ek128_1 r1
  have hpRN : pRN = Nat.add (AggregatePrefix.paySome (AggregatePrefix.raw dc) e m h 1 6 [m - h, h * 4] .R)
      (AggregatePrefix.paySome (AggregatePrefix.raw dc) e m h 0 6 [1] .N) := by
    rw [paySome1_eq, paySome0_eq, hrR 0, hrR 1, hrN0]; rfl
  have hr6 : r6 = Nat.add (Nat.add pRN (AggregatePrefix.paySome (AggregatePrefix.raw dc) e m h 1 6 [m - h, h * 8] .M))
      (AggregatePrefix.payNone (AggregatePrefix.raw dc) e m h 1 6 [m - h, h * 8]) := by
    rw [paySome1_eq, payNone1_eq]
    dsimp only [r6, dl0, dl1, dp0, dp1, ns0, ns1, ds0, ds1, c, m1, h1, w8]
    rw [hstep3, hstep3, ← hbeq_h8, cost1_guard, cost1_guard, hrM6 0, hrM6 1, hrN1 6 0, hrN1 6 1, hrP6 0, hrP6 1, hrS 6 0, hrS 6 1]; rfl
  have hu6 : u6 = AggregatePrefix.paySome (AggregatePrefix.raw dc) e m h 1 6 [m - h, h * 4] .L := by
    rw [paySome1_eq]; dsimp only [u6, u0, u1, dl0, dl1, c, m1, h1, w4]
    rw [hstep1, hstep1, ← hbeq_h4, cost1_guard, hrL6 0, hrL6 1]; rfl
  have hv6 : v6 = Nat.add (AggregatePrefix.paySome (AggregatePrefix.raw dc) e m h 2 6 [(m - h) * (m - h - 1), h * 4 * (m - h) + (m - h) * h * 4, h * 4 * (h - 1) * 4] .I)
      (AggregatePrefix.paySome (AggregatePrefix.raw dc) e m h 2 6 [(m - h) * (m - h - 1), h * 4 * (m - h) + (m - h) * h * 8, h * 4 * (h - 1) * 8] .I) := by
    rw [paySome2_eq, paySome2_eq]
    dsimp only [v6, i0, i1, i2, c, m2, h1, h2, w4]
    rw [cost2_guard _ _ _ _ _ _ _ _ _ (hb0 _) hb1_44 hb2_44,
        cost2_guard _ _ _ _ _ _ _ _ _ (hb0 _) hb1_48 hb2_48,
        hrI2 0, hrI2 1, hrI2 2]; rfl
  have hin : inward = fmin (Nat.add (Nat.add (fdivCeil (deeperPins m h [4]) 2) (deeperPins m h [4]))
      (AggregatePrefix.raw dc e m h .I 0 false 6 0)) Q192 := by
    dsimp only [inward]; rw [div2_eq, ← fdivCeil_eq, hrI0]
  have hr0 : r0 = Nat.add (Nat.add pRN (AggregatePrefix.paySome (AggregatePrefix.raw dc) e m h 1 0 [m - h, h * 8] .M))
      (AggregatePrefix.payNone (AggregatePrefix.raw dc) e m h 1 0 [m - h, h * 8]) := by
    rw [paySome1_eq, payNone1_eq]
    dsimp only [r0, u0, u1, dl0, dl1, dp0, dp1, ns0, ns1, ds0, ds1, c, m1, h1, w8]
    rw [hstep1, hstep1, hstep2, hstep2, ← hbeq_h8, cost1_guard, cost1_guard, hrM0 0, hrM0 1, hrN1 0 0, hrN1 0 1, hrP0 0, hrP0 1, hrS 0 0, hrS 0 1]; rfl
  have hr1 : r1 = Nat.add (Nat.add pRN (AggregatePrefix.paySome (AggregatePrefix.raw dc) e m h 1 1 [m - h, h * 8] .M))
      (AggregatePrefix.payNone (AggregatePrefix.raw dc) e m h 1 1 [m - h, h * 8]) := by
    rw [paySome1_eq, payNone1_eq]
    dsimp only [r1, ek256_1, ek128_1, dl0, dl1, dp0, dp1, ns0, ns1, ds0, ds1, c, m1, h1, w8]
    rw [hstep1, hstep1, hstep2, hstep2, ← hbeq_h8, cost1_guard, cost1_guard, hrM1 0, hrM1 1, hrN1 1 0, hrN1 1 1, hrP1 0, hrP1 1, hrS 1 0, hrS 1 1]; rfl
  unfold AggregatePrefix.quad
  rw [hpc]; dsimp only
  rw [← hpRN, ← hu6, ← hv6, ← hr6, bindN_eq, bindN_eq, bindN_eq, bindN_eq, bindN_eq, bindN_eq, ← hin, ← hr0, ← hr1]
  exact quad_tail_withExtra dc.q r6 u6 v6 inward r0 r1 (Nat.ble_eq.mpr hq35)

theorem quadV3_eq {q e m h : Nat} (hq5 : 5 ≤ q) (he : e < 28) (hm : h ≤ m) :
    let m64 := Nat.sub (Nat.shiftLeft 1 64) 1
    let dn := mkDayNeeds q e m64 (packCaps64 q 64) (packCaps64 q 128) (packCaps64 q 256) (Nat.ble q 35)
    let xs := AggregatePrefix.quad q (AggregatePrefix.raw (buildDeepContext q)) e m h (mkPinCache m h)
    quadV3 dn m h (deeperPins m h [4]) = (xs.getD 0 0, xs.getD 1 0, xs.getD 2 0, xs.getD 3 0) := by
  dsimp only
  unfold mkDayNeeds
  rw [show Nat.blt e 28 = true from Nat.blt_eq.mpr he, bindN_eq]
  obtain ⟨hI, hP, hS, hR, hL, hM, hN⟩ := rawNeeds_spec (q := q) he
  cases hq35 : Nat.ble q 35 with
  | false =>
    have hgt35 : (buildDeepContext q).q > 35 := by
      have : ¬ q ≤ 35 := by intro h0; have := Nat.ble_eq.mpr h0; rw [hq35] at this; cases this
      change q > 35; omega
    simp only [Bool.false_and]
    exact quadV3_noExtra_aux (buildDeepContext q) e m h _ _ _ he hm (Or.inr hgt35) hI hP hS hR hL hM hN
  | true =>
    have hle35 : (buildDeepContext q).q ≤ 35 := Nat.ble_eq.mp hq35
    cases he26 : Nat.ble e 26 with
    | false =>
      have hgt26 : e > 26 := by
        have : ¬ e ≤ 26 := by intro h0; have := Nat.ble_eq.mpr h0; rw [he26] at this; cases this
        omega
      simp only [Bool.true_and]
      exact quadV3_noExtra_aux (buildDeepContext q) e m h _ _ _ he hm (Or.inl hgt26) hI hP hS hR hL hM hN
    | true =>
      have hle26 : e ≤ 26 := Nat.ble_eq.mp he26
      obtain ⟨hxI, hxP, hxL, hxM⟩ := rawNeeds_extra_spec (q := q) hle26
      simp only [Bool.true_and, bindN_eq]
      exact quadV3_withExtra_aux (buildDeepContext q) e m h _ _ _ _ _ hq5 hle26 hle35 hm hI hP hS hR hL hM hN hxI hxP hxL hxM

/-! ## 6. 2-Call `WideDayV3`, Strict `DaySlotV3`, and Static 52-Pattern Unrolled Checker -/

def chooseWide (w total h m e q : Nat) :=
  Nat.beq h m && Nat.ble 17 q && Nat.ble e 27 && Nat.ble w total

theorem chooseWide_eq (w total h m e q : Nat) :
    chooseWide w total h m e q = decide (w ≤ total ∧ h = m ∧ e ≤ 27 ∧ 17 ≤ q) := by
  apply Bool.eq_iff_iff.mpr
  simp only [chooseWide, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨hh, hq⟩, he⟩, hw⟩; exact ⟨hw, Nat.eq_of_beq_eq_true hh, he, hq⟩
  · rintro ⟨hw, rfl, he, hq⟩; exact ⟨⟨⟨Nat.beq_eq.mpr rfl, hq⟩, he⟩, hw⟩

/-- Only 2 `getWide` calls (`false` and `true`), deriving `mode = 1` via `div2`! -/
structure WideDayV3 where
  e : Nat
  w0 : Nat  -- mode 0 = getWide true
  w1 : Nat  -- mode 1 = div2 (w2 + w0)
  w2 : Nat  -- mode 2 = getWide false

def mkWideDayV3 (pb : CertifiedPriceBook) (e m : Nat) : WideDayV3 :=
  bindN (pb.getWide e m false) fun wf =>
  bindN (pb.getWide e m true) fun wt =>
  bindN (div2 (Nat.add wf wt)) fun wm =>
  ⟨e, wt, wm, wf⟩

private theorem wide_aux_0 (a b : Nat) : b = divCeil (0 * a + (2 - 0) * b) 2 := by
  unfold divCeil; omega

private theorem wide_aux_1 (a b : Nat) : div2 (Nat.add a b) = divCeil (1 * a + (2 - 1) * b) 2 := by
  rw [div2_eq]; unfold divCeil; change (a + b + 2 - 1) / 2 = _; omega

private theorem wide_aux_2 (a b : Nat) : a = divCeil (2 * a + (2 - 2) * b) 2 := by
  unfold divCeil; omega

theorem mkWideDayV3_spec (pb : CertifiedPriceBook) (e m : Nat) :
    let wd := mkWideDayV3 pb e m
    wd.e = e ∧
    wd.w2 = pb.getWide e m false ∧
    wd.w0 = pb.wideSplit e m 0 ∧ wd.w1 = pb.wideSplit e m 1 ∧ wd.w2 = pb.wideSplit e m 2 ∧
    wd.w0 = pb.reverseWide e m 0 ∧ wd.w1 = pb.reverseWide e m 1 ∧ wd.w2 = pb.reverseWide e m 2 := by
  have hmk : mkWideDayV3 pb e m =
      ⟨e, pb.getWide e m true, div2 (Nat.add (pb.getWide e m false) (pb.getWide e m true)), pb.getWide e m false⟩ := by
    unfold mkWideDayV3; rw [bindN_eq, bindN_eq, bindN_eq]
  dsimp only; rw [hmk]; dsimp only
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold CertifiedPriceBook.wideSplit; rw [fdivCeil_eq]; exact wide_aux_0 (pb.getWide e m false) (pb.getWide e m true)
  · unfold CertifiedPriceBook.wideSplit; rw [fdivCeil_eq]; exact wide_aux_1 (pb.getWide e m false) (pb.getWide e m true)
  · unfold CertifiedPriceBook.wideSplit; rw [fdivCeil_eq]; exact wide_aux_2 (pb.getWide e m false) (pb.getWide e m true)
  · unfold CertifiedPriceBook.reverseWide; simp only [↓reduceIte]
  · unfold CertifiedPriceBook.reverseWide
    simp only [show ((1 : Nat) = 0) = False from propext ⟨by omega, False.elim⟩, ↓reduceIte, fdivCeil_eq]
    rw [div2_eq]
  · unfold CertifiedPriceBook.reverseWide
    simp only [show ((2 : Nat) = 0) = False from propext ⟨by omega, False.elim⟩,
               show ((2 : Nat) = 1) = False from propext ⟨by omega, False.elim⟩, ↓reduceIte]

structure DaySlotV3 where
  e : Nat
  c1 : Nat
  c21 : Nat
  c221 : Nat
  c2221 : Nat
  c2222 : Nat
  alt0 : Nat
  alt1 : Nat
  alt2 : Nat
  pr : PinPrices
  pw0 : ChargeT
  pw1 : ChargeT
  pw2 : ChargeT

def mkDaySlotFrom (e c1 c21 c221 c2221 c2222 alt0 alt1 alt2 : Nat) (pr : PinPrices)
    (w0 w1 w2 : Nat) : DaySlotV3 :=
  bindN (jointImmediate 0 c1 c21) fun j0 =>
  bindN (jointImmediate 1 c1 c21) fun j1 =>
  bindN (jointImmediate 2 c1 c21) fun j2 =>
  bindN (Nat.add j0 c221) fun t0 =>
  bindN (Nat.add j1 c221) fun t1 =>
  bindN (Nat.add j2 c221) fun t2 =>
  ⟨e, c1, c21, c221, c2221, c2222, alt0, alt1, alt2, pr,
   ⟨⟨j0, c221, c2221, w0⟩, t0⟩,
   ⟨⟨j1, c221, c2221, w1⟩, t1⟩,
   ⟨⟨j2, c221, c2221, w2⟩, t2⟩⟩

def mkDaySlotV3 (pb : AggregateDemand.Field) (qLe79 : Bool) (dn : DayNeeds)
    (wd : WideDayV3) (m h : Nat) (row : PinRow) : DaySlotV3 :=
  let e := wd.e
  match Nat.blt e 28 with
  | false =>
    let comp := pb.broad.getComp e h m
    mkDaySlotFrom e comp.1 comp.2.1 comp.2.2.1 comp.2.2.2.1 comp.2.2.2.2
      (fastDeeperNoncentral e pb.q h m 0) (fastDeeperNoncentral e pb.q h m 1) (fastDeeperNoncentral e pb.q h m 2)
      (pinPrices e m h) wd.w0 wd.w1 wd.w2
  | true =>
    let q4 := match qLe79 with
      | true => quadV3 dn m h row.aPin
      | false =>
        let xs := pb.values e h m
        (xs.getD 0 0, xs.getD 1 0, xs.getD 2 0, xs.getD 3 0)
    bindN q4.1 fun x0 =>
    bindN q4.2.1 fun x1 =>
    bindN (fmin x0 wd.w2) fun rem =>
    bindN (Nat.add rem x1) fun xVal =>
    mkDaySlotFrom e row.aPin row.p44h row.p2 rem xVal q4.2.2.1 q4.2.2.2 (Nat.add x0 x1)
      row.prEarly wd.w0 wd.w1 wd.w2

private theorem mkDaySlotFrom_spec (pb : AggregateDemand.Field) (e m h : Nat)
    (c1 c21 c221 c2221 c2222 alt0 alt1 alt2 : Nat) (pr : PinPrices)
    (hcomp : (c1, c21, c221, c2221, c2222) = AggregatePrefix.getComp AggregatePrefix.values pb e h m)
    (ha0 : alt0 = AggregatePrefix.getAlt AggregatePrefix.values pb e h m 0)
    (ha1 : alt1 = AggregatePrefix.getAlt AggregatePrefix.values pb e h m 1)
    (ha2 : alt2 = AggregatePrefix.getAlt AggregatePrefix.values pb e h m 2)
    (hpr : pr = pinPrices e m h) :
    let ds := mkDaySlotFrom e c1 c21 c221 c2221 c2222 alt0 alt1 alt2 pr
      (pb.broad.reverseWide e m 0) (pb.broad.reverseWide e m 1) (pb.broad.reverseWide e m 2)
    ds.e = e ∧
    (ds.c1, ds.c21, ds.c221, ds.c2221, ds.c2222) = AggregatePrefix.getComp AggregatePrefix.values pb e h m ∧
    ds.alt0 = AggregatePrefix.getAlt AggregatePrefix.values pb e h m 0 ∧
    ds.alt1 = AggregatePrefix.getAlt AggregatePrefix.values pb e h m 1 ∧
    ds.alt2 = AggregatePrefix.getAlt AggregatePrefix.values pb e h m 2 ∧
    ds.pr = pinPrices e m h ∧
    ds.pw0 = ⟨AggregatePrefix.perWindow AggregatePrefix.values pb e m h 0,
      Nat.add (AggregatePrefix.perWindow AggregatePrefix.values pb e m h 0).direct
        (AggregatePrefix.perWindow AggregatePrefix.values pb e m h 0).delayed⟩ ∧
    ds.pw1 = ⟨AggregatePrefix.perWindow AggregatePrefix.values pb e m h 1,
      Nat.add (AggregatePrefix.perWindow AggregatePrefix.values pb e m h 1).direct
        (AggregatePrefix.perWindow AggregatePrefix.values pb e m h 1).delayed⟩ ∧
    ds.pw2 = ⟨AggregatePrefix.perWindow AggregatePrefix.values pb e m h 2,
      Nat.add (AggregatePrefix.perWindow AggregatePrefix.values pb e m h 2).direct
        (AggregatePrefix.perWindow AggregatePrefix.values pb e m h 2).delayed⟩ := by
  unfold mkDaySlotFrom
  dsimp only
  rw [bindN_eq, bindN_eq, bindN_eq, bindN_eq, bindN_eq, bindN_eq]
  dsimp only
  have hpw : ∀ mode, AggregatePrefix.perWindow AggregatePrefix.values pb e m h mode =
      ⟨jointImmediate mode c1 c21, c221, c2221, pb.broad.reverseWide e m mode⟩ := fun mode => by
    unfold AggregatePrefix.perWindow; dsimp only; rw [← hcomp]
  refine ⟨rfl, hcomp, ha0, ha1, ha2, hpr, ?_, ?_, ?_⟩
  · rw [hpw 0]
  · rw [hpw 1]
  · rw [hpw 2]

private theorem mkDaySlotV3_spec_aux (pb : AggregateDemand.Field) (e m h : Nat)
    (hm : h ≤ m) (dn : DayNeeds) (wd : WideDayV3) (row : PinRow)
    (hwe : wd.e = e)
    (hw2f : wd.w2 = pb.broad.getWide e m false)
    (hw0 : wd.w0 = pb.broad.reverseWide e m 0)
    (hw1 : wd.w1 = pb.broad.reverseWide e m 1)
    (hw2 : wd.w2 = pb.broad.reverseWide e m 2)
    (hr1 : row.aPin = fdivCeil (Nat.mul (Nat.add m (Nat.mul 3 h)) Q192) 2040)
    (hr3 : row.p44h = fdivCeil (deeperPins m h [4, 4]) 2)
    (hr4 : row.p2 = Nat.add (deeperPins m h [4, 4]) (deeperPins m h [4, 8]))
    (hr5 : row.prEarly = ⟨deeperPins m h [4, 8], deeperPins m h [4, 4, 4], deeperPins m h [4, 4, 8]⟩)
    (hq4_eq : e < 28 → pb.q ≤ 79 →
      let xs := AggregatePrefix.values pb e h m
      quadV3 dn m h row.aPin = (xs.getD 0 0, xs.getD 1 0, xs.getD 2 0, xs.getD 3 0)) :
    let ds := mkDaySlotV3 pb (Nat.ble pb.q 79) dn wd m h row
    ds.e = e ∧
    (ds.c1, ds.c21, ds.c221, ds.c2221, ds.c2222) = AggregatePrefix.getComp AggregatePrefix.values pb e h m ∧
    ds.alt0 = AggregatePrefix.getAlt AggregatePrefix.values pb e h m 0 ∧
    ds.alt1 = AggregatePrefix.getAlt AggregatePrefix.values pb e h m 1 ∧
    ds.alt2 = AggregatePrefix.getAlt AggregatePrefix.values pb e h m 2 ∧
    ds.pr = pinPrices e m h ∧
    ds.pw0 = ⟨AggregatePrefix.perWindow AggregatePrefix.values pb e m h 0,
      Nat.add (AggregatePrefix.perWindow AggregatePrefix.values pb e m h 0).direct
        (AggregatePrefix.perWindow AggregatePrefix.values pb e m h 0).delayed⟩ ∧
    ds.pw1 = ⟨AggregatePrefix.perWindow AggregatePrefix.values pb e m h 1,
      Nat.add (AggregatePrefix.perWindow AggregatePrefix.values pb e m h 1).direct
        (AggregatePrefix.perWindow AggregatePrefix.values pb e m h 1).delayed⟩ ∧
    ds.pw2 = ⟨AggregatePrefix.perWindow AggregatePrefix.values pb e m h 2,
      Nat.add (AggregatePrefix.perWindow AggregatePrefix.values pb e m h 2).direct
        (AggregatePrefix.perWindow AggregatePrefix.values pb e m h 2).delayed⟩ := by
  have hmin_eq : fmin m h = h := by rw [fmin_eq]; omega
  dsimp only
  unfold mkDaySlotV3
  dsimp only
  rw [hwe]
  by_cases hlt : e < 28
  · rw [show Nat.blt e 28 = true from Nat.blt_eq.mpr hlt]
    have hge : ¬ e ≥ 28 := by omega
    have hq4 : (match Nat.ble pb.q 79 with
        | true => quadV3 dn m h row.aPin
        | false => let xs := pb.values e h m; (xs.getD 0 0, xs.getD 1 0, xs.getD 2 0, xs.getD 3 0)) =
        let xs := AggregatePrefix.values pb e h m
        (xs.getD 0 0, xs.getD 1 0, xs.getD 2 0, xs.getD 3 0) := by
      by_cases h79 : pb.q ≤ 79
      · rw [show Nat.ble pb.q 79 = true from Nat.ble_eq.mpr h79]
        exact hq4_eq hlt h79
      · have hbf : Nat.ble pb.q 79 = false := by
          cases hb : Nat.ble pb.q 79
          · rfl
          · exact absurd (Nat.ble_eq.mp hb) h79
        rw [hbf]; unfold AggregatePrefix.values
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    rw [hq4, bindN_eq, bindN_eq, bindN_eq, bindN_eq, hw0, hw1]
    have hcomp : (row.aPin, row.p44h, row.p2,
        fmin ((AggregatePrefix.values pb e h m).getD 0 0) wd.w2,
        Nat.add (fmin ((AggregatePrefix.values pb e h m).getD 0 0) wd.w2)
          ((AggregatePrefix.values pb e h m).getD 1 0)) =
        AggregatePrefix.getComp AggregatePrefix.values pb e h m := by
      unfold AggregatePrefix.getComp
      rw [if_neg hge, hmin_eq, hw2f, hr1, hr3, hr4]
    have ha0 : (AggregatePrefix.values pb e h m).getD 2 0 = AggregatePrefix.getAlt AggregatePrefix.values pb e h m 0 := by
      unfold AggregatePrefix.getAlt; rw [if_pos hlt]; rfl
    have ha1 : (AggregatePrefix.values pb e h m).getD 3 0 = AggregatePrefix.getAlt AggregatePrefix.values pb e h m 1 := by
      unfold AggregatePrefix.getAlt; rw [if_pos hlt]; rfl
    have ha2 : Nat.add ((AggregatePrefix.values pb e h m).getD 0 0) ((AggregatePrefix.values pb e h m).getD 1 0) =
        AggregatePrefix.getAlt AggregatePrefix.values pb e h m 2 := by
      unfold AggregatePrefix.getAlt; rw [if_pos hlt]; rfl
    have hpr_eq : row.prEarly = pinPrices e m h := by
      unfold pinPrices; rw [if_pos (by omega : e ≤ 27), hr5]
    have := mkDaySlotFrom_spec pb e m h _ _ _ _ _ _ _ _ _ hcomp ha0 ha1 ha2 hpr_eq
    rwa [← hw2] at this
  · have hbf : Nat.blt e 28 = false := by
      cases hb : Nat.blt e 28
      · rfl
      · exact absurd (Nat.blt_eq.mp hb) hlt
    rw [hbf, hw0, hw1, hw2]
    have hge : e ≥ 28 := by omega
    have hcomp : pb.broad.getComp e h m = AggregatePrefix.getComp AggregatePrefix.values pb e h m := by
      unfold AggregatePrefix.getComp; rw [if_pos hge]
    have halt : ∀ mode, fastDeeperNoncentral e pb.q h m mode = AggregatePrefix.getAlt AggregatePrefix.values pb e h m mode := fun mode => by
      unfold AggregatePrefix.getAlt; rw [if_neg (by omega)]
    exact mkDaySlotFrom_spec pb e m h _ _ _ _ _ _ _ _ _ hcomp (halt 0) (halt 1) (halt 2) rfl

private theorem mkDaySlotV3_spec (pb : AggregateDemand.Field) (e m h : Nat)
    (hq5 : 5 ≤ pb.q) (hm : h ≤ m) :
    let m64 := Nat.sub (Nat.shiftLeft 1 64) 1
    let dn := mkDayNeeds pb.q e m64 (packCaps64 pb.q 64) (packCaps64 pb.q 128) (packCaps64 pb.q 256) (Nat.ble pb.q 35)
    let ds := mkDaySlotV3 pb (Nat.ble pb.q 79) dn (mkWideDayV3 pb.broad e m) m h (mkPinRow m h)
    ds.e = e ∧
    (ds.c1, ds.c21, ds.c221, ds.c2221, ds.c2222) = AggregatePrefix.getComp AggregatePrefix.values pb e h m ∧
    ds.alt0 = AggregatePrefix.getAlt AggregatePrefix.values pb e h m 0 ∧
    ds.alt1 = AggregatePrefix.getAlt AggregatePrefix.values pb e h m 1 ∧
    ds.alt2 = AggregatePrefix.getAlt AggregatePrefix.values pb e h m 2 ∧
    ds.pr = pinPrices e m h ∧
    ds.pw0 = ⟨AggregatePrefix.perWindow AggregatePrefix.values pb e m h 0,
      Nat.add (AggregatePrefix.perWindow AggregatePrefix.values pb e m h 0).direct
        (AggregatePrefix.perWindow AggregatePrefix.values pb e m h 0).delayed⟩ ∧
    ds.pw1 = ⟨AggregatePrefix.perWindow AggregatePrefix.values pb e m h 1,
      Nat.add (AggregatePrefix.perWindow AggregatePrefix.values pb e m h 1).direct
        (AggregatePrefix.perWindow AggregatePrefix.values pb e m h 1).delayed⟩ ∧
    ds.pw2 = ⟨AggregatePrefix.perWindow AggregatePrefix.values pb e m h 2,
      Nat.add (AggregatePrefix.perWindow AggregatePrefix.values pb e m h 2).direct
        (AggregatePrefix.perWindow AggregatePrefix.values pb e m h 2).delayed⟩ := by
  have hwd := mkWideDayV3_spec pb.broad e m
  have hpr := mkPinRow_spec m h hm
  have hmin_eq : fmin m h = h := by rw [fmin_eq]; omega
  refine mkDaySlotV3_spec_aux pb e m h hm _ _ _ hwd.1 hwd.2.1 hwd.2.2.2.2.2.1 hwd.2.2.2.2.2.2.1 hwd.2.2.2.2.2.2.2
    hpr.1 hpr.2.2.1 hpr.2.2.2.1 hpr.2.2.2.2 ?_
  intro hlt h79
  dsimp only
  unfold AggregatePrefix.values
  rw [show Nat.ble pb.q 79 = true from Nat.ble_eq.mpr h79]
  change quadV3 _ m h (mkPinRow m h).aPin =
    (let xs := if true = true then bindN m fun m' => bindN (fmin m' h) fun h' => bindN e fun e' =>
      AggregatePrefix.quad pb.q (AggregatePrefix.raw (buildDeepContext pb.q)) e' m' h' (mkPinCache m' h') else pb.values e h m; _)
  rw [if_pos rfl, bindN_eq, hmin_eq, bindN_eq, bindN_eq, hpr.2.1]
  exact quadV3_eq hq5 hlt hm

/-- Fast singleton bill builder factored cleanly for instant soundness proof. -/
def mkSingleBillV3 (c1 c21 c221 c2221 c2222 : Nat) (pr : PinPrices)
    (all altVal e h m mode off : Nat) (fine : Bool) : SingletonBill :=
  let choose := fine && Nat.ble e 27
  let alt := match choose with | true => altVal | false => 0
  let keep := choose && (Nat.blt h m && Nat.ble off 1 && Nat.ble alt (Nat.mul (fmin c2222 all) 2))
  let deep := match keep with
    | true => alt
    | false => fmin (match choose with | true => fmin c2222 alt | false => c2222) all
  let rem := match fine with | true => deep | false => fmin c2221 all
  ⟨immOne mode c1, immTwo mode c21 + cTwo fine mode c221 pr,
   cThree fine mode pr, rem, deep, keep⟩

/-- Fast singleton check specialized to explicit `(mode, off, free, v)` and direct `all, altVal`! -/
def checkSingleV3 (q x : Nat) (f : Book) (m256 m112 w k7 h m mode off all altVal : Nat)
    (ds : DaySlotV3) (fine : Bool) : Bool :=
  let b := mkSingleBillV3 ds.c1 ds.c21 ds.c221 ds.c2221 ds.c2222 ds.pr all altVal ds.e h m mode off fine
  offerW3 x f m256 m112 w k7 b all (chooseWide all b.total h m ds.e q)

private theorem singleBillV3_eq (c1 c21 c221 c2221 c2222 : Nat) (pr : PinPrices)
    (all altVal e h m mode off : Nat) (fine : Bool) :
    mkSingleBillV3 c1 c21 c221 c2221 c2222 pr all altVal e h m mode off fine =
    (let xVal := c2222
     let choose := fine && decide (e ≤ 27)
     let alt := if choose then altVal else 0
     let keep := choose && decide (h < m ∧ off ≤ 1 ∧ alt ≤ fmin xVal all * 2)
     let deep := if keep then alt else fmin (if choose then fmin xVal alt else xVal) all
     let rem := if fine then deep else fmin c2221 all
     ({ one := immOne mode c1, two := immTwo mode c21 + cTwo fine mode c221 pr,
        three := cThree fine mode pr, rem := rem, deep := deep, keep := keep } : SingletonBill)) := by
  unfold mkSingleBillV3
  have h27 : Nat.ble e 27 = decide (e ≤ 27) := by apply Bool.eq_iff_iff.mpr; simp [Nat.ble_eq]
  dsimp only; rw [h27]
  cases fine <;> cases decide (e ≤ 27) <;>
    simp only [Bool.and_false, Bool.and_true, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  have hk : (Nat.blt h m && Nat.ble off 1 && Nat.ble altVal (Nat.mul (fmin c2222 all) 2)) =
      decide (h < m ∧ off ≤ 1 ∧ altVal ≤ fmin c2222 all * 2) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, decide_eq_true_eq]
    change (h < m ∧ off ≤ 1) ∧ altVal ≤ fmin c2222 all * 2 ↔ _
    simp [and_assoc]
  rw [hk]
  cases decide (h < m ∧ off ≤ 1 ∧ altVal ≤ fmin c2222 all * 2) <;> rfl

theorem checkSingleV3_sound {pb : AggregateDemand.Field} {x : Nat} {f : Book}
    {row d a h m mode off e all altVal : Nat} {ds : DaySlotV3} {fine : Bool}
    (hm : h ≤ m)
    (he : ds.e = e)
    (hcomp : (ds.c1, ds.c21, ds.c221, ds.c2221, ds.c2222) = AggregatePrefix.getComp AggregatePrefix.values pb e h m)
    (halt : altVal = AggregatePrefix.getAlt AggregatePrefix.values pb e h m mode)
    (hpr : ds.pr = pinPrices e m h)
    (hall : all = pb.broad.wideSplit e m mode)
    (hok : checkSingleV3 pb.q x f (Nat.sub (Nat.shiftLeft 1 256) 1) (Nat.sub (Nat.shiftLeft 1 112) 1)
      (f.pointers.get row) (Nat.mul (Nat.add (Nat.mul d 11) a) 7) h m mode off all altVal ds fine = true) :
    buy x (AggregatePrefix.singleFees AggregatePrefix.values pb e h m mode off fine)
      (f.entries row d a 1) = true := by
  unfold checkSingleV3 at hok
  have h1 := offerW3_sound hok
  rw [he, hall, chooseWide_eq] at h1
  have hmin : fmin m h = h := by rw [fmin_eq]; omega
  have hsb : mkSingleBillV3 ds.c1 ds.c21 ds.c221 ds.c2221 ds.c2222 ds.pr
      (pb.broad.wideSplit e m mode) altVal e h m mode off fine =
      AggregatePrefix.singletonBill AggregatePrefix.values pb e h m mode off fine := by
    rw [singleBillV3_eq]
    unfold AggregatePrefix.singletonBill
    dsimp only
    simp only [hmin, ← hcomp, ← halt, ← hpr]
  rw [hsb] at h1
  unfold AggregatePrefix.singleFees
  dsimp only
  exact h1

/-- Static 52-pattern checker (ZERO `List.map`, ZERO `List.foldl`, ZERO `ActivePat`, ZERO `windowFromDays`!).
    Splits into 3 modular helpers for fast elaboration and clean proofs. -/
def checkSingles01 (q x : Nat) (f : Book) (m256 m112 k7 h m : Nat)
    (wd0 wd1 : WideDayV3) (ds0 ds1 : DaySlotV3) : Bool :=
  let fine0 := Nat.ble ds0.e 35
  let fine1 := Nat.ble ds1.e 35
  checkSingleV3 q x f m256 m112 (f.pointers.get 1) k7 h m 0 0 wd0.w0 ds0.alt0 ds0 fine0 &&
  checkSingleV3 q x f m256 m112 (f.pointers.get 2) k7 h m 0 0 wd0.w0 ds0.alt0 ds0 false &&
  checkSingleV3 q x f m256 m112 (f.pointers.get 16) k7 h m 1 0 wd0.w1 ds0.alt1 ds0 fine0 &&
  checkSingleV3 q x f m256 m112 (f.pointers.get 17) k7 h m 1 0 wd0.w1 ds0.alt1 ds0 false &&
  checkSingleV3 q x f m256 m112 (f.pointers.get 26) k7 h m 2 0 wd0.w2 ds0.alt2 ds0 fine0 &&
  checkSingleV3 q x f m256 m112 (f.pointers.get 27) k7 h m 2 0 wd0.w2 ds0.alt2 ds0 false &&
  checkSingleV3 q x f m256 m112 (f.pointers.get 36) k7 h m 0 1 wd1.w0 ds1.alt0 ds1 fine1 &&
  checkSingleV3 q x f m256 m112 (f.pointers.get 37) k7 h m 0 1 wd1.w0 ds1.alt0 ds1 false &&
  checkSingleV3 q x f m256 m112 (f.pointers.get 41) k7 h m 1 1 wd1.w1 ds1.alt1 ds1 fine1 &&
  checkSingleV3 q x f m256 m112 (f.pointers.get 42) k7 h m 1 1 wd1.w1 ds1.alt1 ds1 false &&
  checkSingleV3 q x f m256 m112 (f.pointers.get 45) k7 h m 2 1 wd1.w2 ds1.alt2 ds1 fine1 &&
  checkSingleV3 q x f m256 m112 (f.pointers.get 46) k7 h m 2 1 wd1.w2 ds1.alt2 ds1 false

def checkSingles2 (q x : Nat) (f : Book) (m256 m112 k7 h m : Nat)
    (wd2 : WideDayV3) (ds2 : DaySlotV3) : Bool :=
  let fine2 := Nat.ble ds2.e 35
  checkSingleV3 q x f m256 m112 (f.pointers.get 49) k7 h m 0 2 wd2.w0 ds2.alt0 ds2 fine2 &&
  checkSingleV3 q x f m256 m112 (f.pointers.get 52) k7 h m 0 2 wd2.w0 ds2.alt0 ds2 false &&
  checkSingleV3 q x f m256 m112 (f.pointers.get 50) k7 h m 1 2 wd2.w1 ds2.alt1 ds2 fine2 &&
  checkSingleV3 q x f m256 m112 (f.pointers.get 53) k7 h m 1 2 wd2.w1 ds2.alt1 ds2 false &&
  checkSingleV3 q x f m256 m112 (f.pointers.get 51) k7 h m 2 2 wd2.w2 ds2.alt2 ds2 fine2 &&
  checkSingleV3 q x f m256 m112 (f.pointers.get 54) k7 h m 2 2 wd2.w2 ds2.alt2 ds2 false

/-- Shared 7 `0-1` 2-hit prefixes + all 15 child 3-hit patterns (reusing `Prefix2`!). -/
def checkPairs01AndTriples (x : Nat) (f : Book) (m256 k3 : Nat) (use2 : Bool)
    (ds0 ds1 ds2 : DaySlotV3) : Bool :=
  (withPrefix2 ds0.pw0 ds1.pw0 fun p2 =>
    check2W x f m256 (f.pointers.get 6) k3 p2 &&
    match use2 with
    | false => true
    | true =>
      check3W x f m256 (f.pointers.get 3) k3 p2 ds2.pw0 &&
      check3W x f m256 (f.pointers.get 4) k3 p2 ds2.pw1 &&
      check3W x f m256 (f.pointers.get 5) k3 p2 ds2.pw2) &&
  (withPrefix2 ds0.pw0 ds1.pw1 fun p2 =>
    check2W x f m256 (f.pointers.get 9) k3 p2 &&
    match use2 with
    | false => true
    | true =>
      check3W x f m256 (f.pointers.get 7) k3 p2 ds2.pw0 &&
      check3W x f m256 (f.pointers.get 8) k3 p2 ds2.pw1) &&
  (withPrefix2 ds0.pw0 ds1.pw2 fun p2 =>
    check2W x f m256 (f.pointers.get 12) k3 p2 &&
    match use2 with
    | false => true
    | true =>
      check3W x f m256 (f.pointers.get 10) k3 p2 ds2.pw0 &&
      check3W x f m256 (f.pointers.get 11) k3 p2 ds2.pw2) &&
  (withPrefix2 ds0.pw1 ds1.pw0 fun p2 =>
    check2W x f m256 (f.pointers.get 20) k3 p2 &&
    match use2 with
    | false => true
    | true =>
      check3W x f m256 (f.pointers.get 18) k3 p2 ds2.pw0 &&
      check3W x f m256 (f.pointers.get 19) k3 p2 ds2.pw1) &&
  (withPrefix2 ds0.pw1 ds1.pw1 fun p2 =>
    check2W x f m256 (f.pointers.get 23) k3 p2 &&
    match use2 with
    | false => true
    | true =>
      check3W x f m256 (f.pointers.get 21) k3 p2 ds2.pw0 &&
      check3W x f m256 (f.pointers.get 22) k3 p2 ds2.pw1) &&
  (withPrefix2 ds0.pw2 ds1.pw0 fun p2 =>
    check2W x f m256 (f.pointers.get 30) k3 p2 &&
    match use2 with
    | false => true
    | true =>
      check3W x f m256 (f.pointers.get 28) k3 p2 ds2.pw0 &&
      check3W x f m256 (f.pointers.get 29) k3 p2 ds2.pw2) &&
  (withPrefix2 ds0.pw2 ds1.pw2 fun p2 =>
    check2W x f m256 (f.pointers.get 33) k3 p2 &&
    match use2 with
    | false => true
    | true =>
      check3W x f m256 (f.pointers.get 31) k3 p2 ds2.pw0 &&
      check3W x f m256 (f.pointers.get 32) k3 p2 ds2.pw2)

/-- Remaining 14 `0-2` and `1-2` 2-hit patterns (skipped when `j = 36`). -/
def checkPairs0212 (x : Nat) (f : Book) (m256 k3 : Nat) (ds0 ds1 ds2 : DaySlotV3) : Bool :=
  withPrefix2 ds0.pw0 ds2.pw0 (check2W x f m256 (f.pointers.get 13) k3) &&
  withPrefix2 ds0.pw0 ds2.pw1 (check2W x f m256 (f.pointers.get 14) k3) &&
  withPrefix2 ds0.pw0 ds2.pw2 (check2W x f m256 (f.pointers.get 15) k3) &&
  withPrefix2 ds0.pw1 ds2.pw0 (check2W x f m256 (f.pointers.get 24) k3) &&
  withPrefix2 ds0.pw1 ds2.pw1 (check2W x f m256 (f.pointers.get 25) k3) &&
  withPrefix2 ds0.pw2 ds2.pw0 (check2W x f m256 (f.pointers.get 34) k3) &&
  withPrefix2 ds0.pw2 ds2.pw2 (check2W x f m256 (f.pointers.get 35) k3) &&
  withPrefix2 ds1.pw0 ds2.pw0 (check2W x f m256 (f.pointers.get 38) k3) &&
  withPrefix2 ds1.pw0 ds2.pw1 (check2W x f m256 (f.pointers.get 39) k3) &&
  withPrefix2 ds1.pw0 ds2.pw2 (check2W x f m256 (f.pointers.get 40) k3) &&
  withPrefix2 ds1.pw1 ds2.pw0 (check2W x f m256 (f.pointers.get 43) k3) &&
  withPrefix2 ds1.pw1 ds2.pw1 (check2W x f m256 (f.pointers.get 44) k3) &&
  withPrefix2 ds1.pw2 ds2.pw0 (check2W x f m256 (f.pointers.get 47) k3) &&
  withPrefix2 ds1.pw2 ds2.pw2 (check2W x f m256 (f.pointers.get 48) k3)

def testAtA3 (pb : AggregateDemand.Field) (x : Nat) (f : Book)
    (m256 m112 d m : Nat) (qLe79 use2 same01 : Bool) (dn0 dn1 dn2 : DayNeeds)
    (wd0 wd1 wd2 : WideDayV3) (a : Nat) : Bool :=
  bindN (fmin m (hFromSlot m a)) fun h =>
  bindN (Nat.add (Nat.mul d 11) a) fun slotIdx =>
  bindN (Nat.mul slotIdx 3) fun k3 =>
  bindN (Nat.mul slotIdx 7) fun k7 =>
  let row := mkPinRow m h
  let ds0 := mkDaySlotV3 pb qLe79 dn0 wd0 m h row
  let ds1 := match same01 with | true => ds0 | false => mkDaySlotV3 pb qLe79 dn1 wd1 m h row
  let ds2 := match use2 with | true => mkDaySlotV3 pb qLe79 dn2 wd2 m h row | false => ds1
  checkSingles01 pb.q x f m256 m112 k7 h m wd0 wd1 ds0 ds1 &&
  checkPairs01AndTriples x f m256 k3 use2 ds0 ds1 ds2 &&
  (match use2 with
   | false => true
   | true =>
     checkSingles2 pb.q x f m256 m112 k7 h m wd2 ds2 &&
     checkPairs0212 x f m256 k3 ds0 ds1 ds2)

def testAtD3 (pb : AggregateDemand.Field) (x : Nat) (f : Book)
    (m256 m112 e0 e1 e2 : Nat) (qLe79 use2 same01 : Bool) (dn0 dn1 dn2 : DayNeeds) (d : Nat) : Bool :=
  bindN (fmax 2 (Nat.sub pb.q d)) fun m =>
  let wd0 := mkWideDayV3 pb.broad e0 m
  let wd1 := match same01 with | true => wd0 | false => mkWideDayV3 pb.broad e1 m
  let wd2 := match use2 with | true => mkWideDayV3 pb.broad e2 m | false => wd1
  (List.range 11).all (testAtA3 pb x f m256 m112 d m qLe79 use2 same01 dn0 dn1 dn2 wd0 wd1 wd2)

def testAtK3 (D : AggregateDemand.Geometry) (b : AggregateMoment.Band) (f : Book)
    (m256 m112 mask64 e0 e1 e2 : Nat) (use2 same01 : Bool) (ds : List Nat) (k : Nat) : Bool :=
  bindN (max 5 k) fun q =>
  bindN (Nat.sub q b.shift) fun x =>
  let pb := D q
  match Nat.ble 5 pb.q with
  | false => false
  | true =>
    let qLe79 := Nat.ble pb.q 79
    let qLe35 := Nat.ble pb.q 35
    let c64 := packCaps64 pb.q 64
    let c128 := packCaps64 pb.q 128
    let c256 := packCaps64 pb.q 256
    let dn0 := mkDayNeeds pb.q e0 mask64 c64 c128 c256 qLe35
    let dn1 := match same01 with | true => dn0 | false => mkDayNeeds pb.q e1 mask64 c64 c128 c256 qLe35
    let dn2 := match use2 with | true => mkDayNeeds pb.q e2 mask64 c64 c128 c256 qLe35 | false => dn1
    ds.all (testAtD3 pb x f m256 m112 e0 e1 e2 qLe79 use2 same01 dn0 dn1 dn2)

def testBookV3 (D : AggregateDemand.Geometry) (b : AggregateMoment.Band) (j : Nat) (f : Book)
    (ds : List Nat) (qs : List Nat) : Bool :=
  bindN (Nat.sub (Nat.shiftLeft 1 256) 1) fun m256 =>
  bindN (Nat.sub (Nat.shiftLeft 1 112) 1) fun m112 =>
  bindN (Nat.sub (Nat.shiftLeft 1 64) 1) fun mask64 =>
  bindN (Nat.sub j 1) fun e0 =>
  bindN j fun e1 =>
  bindN (Nat.add j 1) fun e2 =>
  let use2 := !Nat.beq j 36
  let same01 := Nat.beq j 0
  qs.all (testAtK3 D b f m256 m112 mask64 e0 e1 e2 use2 same01 ds)

/-- Check MULTIPLE books for the SAME `qs` in a single `decide +kernel`, sharing `AggregatePrefix.chain`! -/
def testBooksV3 (D : AggregateDemand.Geometry) (b : AggregateMoment.Band)
    (books : List (Nat × Book)) (ds : List Nat) (qs : List Nat) : Bool :=
  books.all fun jf => testBookV3 D b jf.1 jf.2 ds qs

/-! ## 7. Soundness Proof of `testBookV3` & `testBooksV3` -/

private theorem withPrefix2_eq (c0 c1 : Charges) (k : Prefix2 → Bool) :
    withPrefix2 ⟨c0, Nat.add c0.direct c0.delayed⟩ ⟨c1, Nat.add c1.direct c1.delayed⟩ k =
    k ⟨(accumulate [c0, c1]).pref, (accumulate [c0, c1]).direct,
       (accumulate [c0, c1]).compact, (accumulate [c0, c1]).wide⟩ := by
  have h1 : withPrefix2 ⟨c0, Nat.add c0.direct c0.delayed⟩ ⟨c1, Nat.add c1.direct c1.delayed⟩ k =
      k ⟨divQ192 (Nat.mul c0.broad c1.broad),
         Nat.mul c0.direct c1.direct,
         Nat.mul (Nat.add c0.direct c0.delayed) (Nat.add c1.direct c1.delayed),
         divQ192 (Nat.add (Nat.mul c0.remaining (Nat.add c1.direct c1.delayed)) (Nat.mul c0.broad c1.remaining))⟩ := by
    unfold withPrefix2; rw [bindN_eq, bindN_eq, bindN_eq]
  have h2 : ∀ (b : Bill),
      b = ⟨divQ192 (Nat.mul c0.broad c1.broad),
           Nat.mul c0.direct c1.direct,
           Nat.mul (Nat.add c0.direct c0.delayed) (Nat.add c1.direct c1.delayed),
           divQ192 (Nat.add (Nat.mul c0.remaining (Nat.add c1.direct c1.delayed)) (Nat.mul c0.broad c1.remaining))⟩ →
      k ⟨divQ192 (Nat.mul c0.broad c1.broad),
         Nat.mul c0.direct c1.direct,
         Nat.mul (Nat.add c0.direct c0.delayed) (Nat.add c1.direct c1.delayed),
         divQ192 (Nat.add (Nat.mul c0.remaining (Nat.add c1.direct c1.delayed)) (Nat.mul c0.broad c1.remaining))⟩ =
      k ⟨b.pref, b.direct, b.compact, b.wide⟩ := by
    rintro b rfl; rfl
  exact h1.trans (h2 (accumulate [c0, c1]) (accumulate_two c0 c1))

theorem refinePair_0 (e : Nat) : refinePair e 0 false = Nat.ble e 35 := by
  apply Bool.eq_iff_iff.mpr; simp [refinePair, Nat.ble_eq]

theorem refinePair_1 (e : Nat) : refinePair e 1 false = false := by
  apply Bool.eq_iff_iff.mpr; simp [refinePair]

theorem refinePair_2f (e : Nat) : refinePair e 2 false = Nat.ble e 35 := by
  apply Bool.eq_iff_iff.mpr; simp [refinePair, Nat.ble_eq]

theorem refinePair_2t (e : Nat) : refinePair e 2 true = false := by
  apply Bool.eq_iff_iff.mpr; simp [refinePair]

theorem match_beq_zero {α : Type} (j : Nat) (f : Nat → α) :
    (match Nat.beq j 0 with | true => f (Nat.sub j 1) | false => f j) = f j := by
  cases j <;> rfl

theorem canUse_use2 {j : Nat} {hs : List Hit}
    (ht : ∃ t ∈ hs, t.offset = 2) (hc : canUse j hs = true) : (!Nat.beq j 36) = true := by
  rcases ht with ⟨t, ht, hoff⟩
  unfold canUse at hc
  cases hj : Nat.beq j 36 with
  | false => rfl
  | true =>
    rw [hj] at hc
    have h1 := List.all_eq_true.mp hc t ht
    rw [hoff] at h1; cases h1

theorem lt_52_split {P : Nat → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15) (h16 : P 16) (h17 : P 17) (h18 : P 18) (h19 : P 19) (h20 : P 20) (h21 : P 21) (h22 : P 22) (h23 : P 23) (h24 : P 24) (h25 : P 25) (h26 : P 26) (h27 : P 27) (h28 : P 28) (h29 : P 29) (h30 : P 30) (h31 : P 31) (h32 : P 32) (h33 : P 33) (h34 : P 34) (h35 : P 35) (h36 : P 36) (h37 : P 37) (h38 : P 38) (h39 : P 39) (h40 : P 40) (h41 : P 41) (h42 : P 42) (h43 : P 43) (h44 : P 44) (h45 : P 45) (h46 : P 46) (h47 : P 47) (h48 : P 48) (h49 : P 49) (h50 : P 50) (h51 : P 51) : ∀ p, p < 52 → P p := by
  intro p hp
  match p with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5
  | 6 => exact h6
  | 7 => exact h7
  | 8 => exact h8
  | 9 => exact h9
  | 10 => exact h10
  | 11 => exact h11
  | 12 => exact h12
  | 13 => exact h13
  | 14 => exact h14
  | 15 => exact h15
  | 16 => exact h16
  | 17 => exact h17
  | 18 => exact h18
  | 19 => exact h19
  | 20 => exact h20
  | 21 => exact h21
  | 22 => exact h22
  | 23 => exact h23
  | 24 => exact h24
  | 25 => exact h25
  | 26 => exact h26
  | 27 => exact h27
  | 28 => exact h28
  | 29 => exact h29
  | 30 => exact h30
  | 31 => exact h31
  | 32 => exact h32
  | 33 => exact h33
  | 34 => exact h34
  | 35 => exact h35
  | 36 => exact h36
  | 37 => exact h37
  | 38 => exact h38
  | 39 => exact h39
  | 40 => exact h40
  | 41 => exact h41
  | 42 => exact h42
  | 43 => exact h43
  | 44 => exact h44
  | 45 => exact h45
  | 46 => exact h46
  | 47 => exact h47
  | 48 => exact h48
  | 49 => exact h49
  | 50 => exact h50
  | 51 => exact h51
  | _ + 52 => omega

private theorem unwrap_p2 {c0 c1 : ChargeT} {c0' c1' : Charges} {k : Prefix2 → Bool}
    (h0 : c0 = ⟨c0', Nat.add c0'.direct c0'.delayed⟩)
    (h1 : c1 = ⟨c1', Nat.add c1'.direct c1'.delayed⟩)
    (h : withPrefix2 c0 c1 k = true) :
    k ⟨(accumulate [c0', c1']).pref, (accumulate [c0', c1']).direct,
       (accumulate [c0', c1']).compact, (accumulate [c0', c1']).wide⟩ = true := by
  rw [h0, h1, withPrefix2_eq] at h; exact h

theorem goal_empty (pb : AggregateDemand.Field) (x j d m a : Nat) (f : Book) :
    (buy x (AggregatePrefix.feesClean AggregatePrefix.values pb j [] (hFromSlot m a) false m) (f.entries 0 d a 0) && true) = true := by
  change (buy x [⟨0, 0, 0, Q192, 0⟩] (f.entries 0 d a 0) && true) = true
  rw [buy_empty_true]; rfl

private theorem goal_s01f {pb : AggregateDemand.Field} {x j d m a h' e row mode off all altVal : Nat}
    {f : Book} {ds : DaySlotV3}
    (hh_le : h' ≤ m) (hh_comm : fmin (hFromSlot m a) m = h') (hd : j + off - 1 = e)
    (he : ds.e = e) (hc : (ds.c1, ds.c21, ds.c221, ds.c2221, ds.c2222) = AggregatePrefix.getComp AggregatePrefix.values pb e h' m)
    (ha : altVal = AggregatePrefix.getAlt AggregatePrefix.values pb e h' m mode) (hpr : ds.pr = pinPrices e m h')
    (hw : all = pb.broad.wideSplit e m mode)
    (hs : checkSingleV3 pb.q x f (Nat.sub (Nat.shiftLeft 1 256) 1) (Nat.sub (Nat.shiftLeft 1 112) 1)
      (f.pointers.get row) (Nat.mul (Nat.add (Nat.mul d 11) a) 7) h' m mode off all altVal ds (Nat.ble ds.e 35) = true) :
    (buy x (AggregatePrefix.feesClean AggregatePrefix.values pb j [⟨off, mode, 0⟩] (hFromSlot m a) false m) (f.entries row d a 1) && true) = true := by
  change (buy x (AggregatePrefix.singleFees AggregatePrefix.values pb (j + off - 1) (fmin (hFromSlot m a) m) m mode off (refinePair (j + off - 1) 0 false)) (f.entries row d a 1) && true) = true
  rw [Bool.and_true, hd, hh_comm, refinePair_0]
  rw [he] at hs
  exact checkSingleV3_sound hh_le he hc ha hpr hw hs

private theorem goal_s01c {pb : AggregateDemand.Field} {x j d m a h' e row mode off all altVal : Nat}
    {f : Book} {ds : DaySlotV3}
    (hh_le : h' ≤ m) (hh_comm : fmin (hFromSlot m a) m = h') (hd : j + off - 1 = e)
    (he : ds.e = e) (hc : (ds.c1, ds.c21, ds.c221, ds.c2221, ds.c2222) = AggregatePrefix.getComp AggregatePrefix.values pb e h' m)
    (ha : altVal = AggregatePrefix.getAlt AggregatePrefix.values pb e h' m mode) (hpr : ds.pr = pinPrices e m h')
    (hw : all = pb.broad.wideSplit e m mode)
    (hs : checkSingleV3 pb.q x f (Nat.sub (Nat.shiftLeft 1 256) 1) (Nat.sub (Nat.shiftLeft 1 112) 1)
      (f.pointers.get row) (Nat.mul (Nat.add (Nat.mul d 11) a) 7) h' m mode off all altVal ds false = true) :
    (buy x (AggregatePrefix.feesClean AggregatePrefix.values pb j [⟨off, mode, 1⟩] (hFromSlot m a) false m) (f.entries row d a 1) && true) = true := by
  change (buy x (AggregatePrefix.singleFees AggregatePrefix.values pb (j + off - 1) (fmin (hFromSlot m a) m) m mode off (refinePair (j + off - 1) 1 false)) (f.entries row d a 1) && true) = true
  rw [Bool.and_true, hd, hh_comm, refinePair_1]
  exact checkSingleV3_sound hh_le he hc ha hpr hw hs

private theorem goal_s2 {pb : AggregateDemand.Field} {x j d m a h' e rowf rowt mode all altVal : Nat}
    {f : Book} {ds : DaySlotV3}
    (hh_le : h' ≤ m) (hh_comm : fmin (hFromSlot m a) m = h') (hd : j + 2 - 1 = e)
    (he : ds.e = e) (hc : (ds.c1, ds.c21, ds.c221, ds.c2221, ds.c2222) = AggregatePrefix.getComp AggregatePrefix.values pb e h' m)
    (ha : altVal = AggregatePrefix.getAlt AggregatePrefix.values pb e h' m mode) (hpr : ds.pr = pinPrices e m h')
    (hw : all = pb.broad.wideSplit e m mode)
    (hsf : checkSingleV3 pb.q x f (Nat.sub (Nat.shiftLeft 1 256) 1) (Nat.sub (Nat.shiftLeft 1 112) 1)
      (f.pointers.get rowf) (Nat.mul (Nat.add (Nat.mul d 11) a) 7) h' m mode 2 all altVal ds (Nat.ble ds.e 35) = true)
    (hst : checkSingleV3 pb.q x f (Nat.sub (Nat.shiftLeft 1 256) 1) (Nat.sub (Nat.shiftLeft 1 112) 1)
      (f.pointers.get rowt) (Nat.mul (Nat.add (Nat.mul d 11) a) 7) h' m mode 2 all altVal ds false = true) :
    (buy x (AggregatePrefix.feesClean AggregatePrefix.values pb j [⟨2, mode, 2⟩] (hFromSlot m a) false m) (f.entries rowf d a 1) &&
     buy x (AggregatePrefix.feesClean AggregatePrefix.values pb j [⟨2, mode, 2⟩] (hFromSlot m a) true m) (f.entries rowt d a 1)) = true := by
  change (buy x (AggregatePrefix.singleFees AggregatePrefix.values pb (j + 2 - 1) (fmin (hFromSlot m a) m) m mode 2 (refinePair (j + 2 - 1) 2 false)) (f.entries rowf d a 1) &&
          buy x (AggregatePrefix.singleFees AggregatePrefix.values pb (j + 2 - 1) (fmin (hFromSlot m a) m) m mode 2 (refinePair (j + 2 - 1) 2 true)) (f.entries rowt d a 1)) = true
  rw [Bool.and_eq_true, hd, hh_comm, refinePair_2f, refinePair_2t]
  rw [he] at hsf
  exact ⟨checkSingleV3_sound hh_le he hc ha hpr hw hsf, checkSingleV3_sound hh_le he hc ha hpr hw hst⟩

private theorem goal_p01 {pb : AggregateDemand.Field} {x j d m a h' e0 e1 row m0 m1 : Nat} {f : Book}
    (hh_comm : fmin (hFromSlot m a) m = h') (hd0 : j + 0 - 1 = e0) (hd1 : j + 1 - 1 = e1)
    (hp : check2W x f (Nat.sub (Nat.shiftLeft 1 256) 1) (f.pointers.get row) (Nat.mul (Nat.add (Nat.mul d 11) a) 3)
      ⟨(accumulate [AggregatePrefix.perWindow AggregatePrefix.values pb e0 m h' m0, AggregatePrefix.perWindow AggregatePrefix.values pb e1 m h' m1]).pref,
       (accumulate [AggregatePrefix.perWindow AggregatePrefix.values pb e0 m h' m0, AggregatePrefix.perWindow AggregatePrefix.values pb e1 m h' m1]).direct,
       (accumulate [AggregatePrefix.perWindow AggregatePrefix.values pb e0 m h' m0, AggregatePrefix.perWindow AggregatePrefix.values pb e1 m h' m1]).compact,
       (accumulate [AggregatePrefix.perWindow AggregatePrefix.values pb e0 m h' m0, AggregatePrefix.perWindow AggregatePrefix.values pb e1 m h' m1]).wide⟩ = true) :
    (buy x (AggregatePrefix.feesClean AggregatePrefix.values pb j [⟨0, m0, 2⟩, ⟨1, m1, 2⟩] (hFromSlot m a) false m) (f.entries row d a 2) && true) = true := by
  change (buy x (manyFees [AggregatePrefix.perWindow AggregatePrefix.values pb (j + 0 - 1) m (fmin (hFromSlot m a) m) m0, AggregatePrefix.perWindow AggregatePrefix.values pb (j + 1 - 1) m (fmin (hFromSlot m a) m) m1]) (f.entries row d a 2) && true) = true
  rw [Bool.and_true, hh_comm, hd0, hd1]
  exact check2W_sound rfl hp

private theorem goal_p2 {pb : AggregateDemand.Field} {x j d m a h' e0 e2 row o0 m0 m2 : Nat} {f : Book} {c0 c2 : ChargeT}
    (hh_comm : fmin (hFromSlot m a) m = h') (hd0 : j + o0 - 1 = e0) (hd2 : j + 2 - 1 = e2)
    (hc0 : c0 = ⟨AggregatePrefix.perWindow AggregatePrefix.values pb e0 m h' m0, Nat.add (AggregatePrefix.perWindow AggregatePrefix.values pb e0 m h' m0).direct (AggregatePrefix.perWindow AggregatePrefix.values pb e0 m h' m0).delayed⟩)
    (hc2 : c2 = ⟨AggregatePrefix.perWindow AggregatePrefix.values pb e2 m h' m2, Nat.add (AggregatePrefix.perWindow AggregatePrefix.values pb e2 m h' m2).direct (AggregatePrefix.perWindow AggregatePrefix.values pb e2 m h' m2).delayed⟩)
    (hp : withPrefix2 c0 c2 (check2W x f (Nat.sub (Nat.shiftLeft 1 256) 1) (f.pointers.get row) (Nat.mul (Nat.add (Nat.mul d 11) a) 3)) = true) :
    (buy x (AggregatePrefix.feesClean AggregatePrefix.values pb j [⟨o0, m0, 2⟩, ⟨2, m2, 2⟩] (hFromSlot m a) false m) (f.entries row d a 2) && true) = true := by
  have hp' := unwrap_p2 hc0 hc2 hp
  change (buy x (manyFees [AggregatePrefix.perWindow AggregatePrefix.values pb (j + o0 - 1) m (fmin (hFromSlot m a) m) m0, AggregatePrefix.perWindow AggregatePrefix.values pb (j + 2 - 1) m (fmin (hFromSlot m a) m) m2]) (f.entries row d a 2) && true) = true
  rw [Bool.and_true, hh_comm, hd0, hd2]
  exact check2W_sound rfl hp'

private theorem goal_t3 {pb : AggregateDemand.Field} {x j d m a h' e0 e1 e2 row m0 m1 m2 : Nat} {f : Book} {c2 : ChargeT}
    (hh_comm : fmin (hFromSlot m a) m = h') (hd0 : j + 0 - 1 = e0) (hd1 : j + 1 - 1 = e1) (hd2 : j + 2 - 1 = e2)
    (hc2 : c2 = ⟨AggregatePrefix.perWindow AggregatePrefix.values pb e2 m h' m2, Nat.add (AggregatePrefix.perWindow AggregatePrefix.values pb e2 m h' m2).direct (AggregatePrefix.perWindow AggregatePrefix.values pb e2 m h' m2).delayed⟩)
    (hp : check3W x f (Nat.sub (Nat.shiftLeft 1 256) 1) (f.pointers.get row) (Nat.mul (Nat.add (Nat.mul d 11) a) 3)
      ⟨(accumulate [AggregatePrefix.perWindow AggregatePrefix.values pb e0 m h' m0, AggregatePrefix.perWindow AggregatePrefix.values pb e1 m h' m1]).pref,
       (accumulate [AggregatePrefix.perWindow AggregatePrefix.values pb e0 m h' m0, AggregatePrefix.perWindow AggregatePrefix.values pb e1 m h' m1]).direct,
       (accumulate [AggregatePrefix.perWindow AggregatePrefix.values pb e0 m h' m0, AggregatePrefix.perWindow AggregatePrefix.values pb e1 m h' m1]).compact,
       (accumulate [AggregatePrefix.perWindow AggregatePrefix.values pb e0 m h' m0, AggregatePrefix.perWindow AggregatePrefix.values pb e1 m h' m1]).wide⟩ c2 = true) :
    (buy x (AggregatePrefix.feesClean AggregatePrefix.values pb j [⟨0, m0, 2⟩, ⟨1, m1, 2⟩, ⟨2, m2, 2⟩] (hFromSlot m a) false m) (f.entries row d a 3) && true) = true := by
  change (buy x (manyFees [AggregatePrefix.perWindow AggregatePrefix.values pb (j + 0 - 1) m (fmin (hFromSlot m a) m) m0, AggregatePrefix.perWindow AggregatePrefix.values pb (j + 1 - 1) m (fmin (hFromSlot m a) m) m1, AggregatePrefix.perWindow AggregatePrefix.values pb (j + 2 - 1) m (fmin (hFromSlot m a) m) m2]) (f.entries row d a 3) && true) = true
  rw [Bool.and_true, hh_comm, hd0, hd1, hd2]
  exact check3W_sound rfl hc2 hp

theorem contra_s2 {j m2 : Nat} {P : Prop}
    (hc : canUse j [⟨2, m2, 2⟩] = true) (hf : false = !Nat.beq j 36) : P := by
  have := hf.trans (canUse_use2 ⟨⟨2, m2, 2⟩, List.Mem.head _, rfl⟩ hc); cases this

theorem contra_p2 {j o0 m0 m2 : Nat} {P : Prop}
    (hc : canUse j [⟨o0, m0, 2⟩, ⟨2, m2, 2⟩] = true) (hf : false = !Nat.beq j 36) : P := by
  have := hf.trans (canUse_use2 ⟨⟨2, m2, 2⟩, by simp, rfl⟩ hc); cases this

theorem contra_t3 {j o0 m0 o1 m1 m2 : Nat} {P : Prop}
    (hc : canUse j [⟨o0, m0, 2⟩, ⟨o1, m1, 2⟩, ⟨2, m2, 2⟩] = true) (hf : false = !Nat.beq j 36) : P := by
  have := hf.trans (canUse_use2 ⟨⟨2, m2, 2⟩, by simp, rfl⟩ hc); cases this

private theorem testAtA3_pat_sound_aux (pb : AggregateDemand.Field) (x j d m a p h' : Nat) (f : Book)
    (use2 : Bool)
    (hh_le : h' ≤ m) (hh_comm : fmin (hFromSlot m a) m = h')
    (hp : p < 52) (hcan : canUse j (hitTab.get p) = true)
    (wd0 wd1 wd2 : WideDayV3) (ds0 ds1 ds2 : DaySlotV3)
    (hw0_0 : wd0.w0 = pb.broad.wideSplit (Nat.sub j 1) m 0)
    (hw0_1 : wd0.w1 = pb.broad.wideSplit (Nat.sub j 1) m 1)
    (hw0_2 : wd0.w2 = pb.broad.wideSplit (Nat.sub j 1) m 2)
    (hw1_0 : wd1.w0 = pb.broad.wideSplit j m 0)
    (hw1_1 : wd1.w1 = pb.broad.wideSplit j m 1)
    (hw1_2 : wd1.w2 = pb.broad.wideSplit j m 2)
    (hw2_0 : wd2.w0 = pb.broad.wideSplit (Nat.add j 1) m 0)
    (hw2_1 : wd2.w1 = pb.broad.wideSplit (Nat.add j 1) m 1)
    (hw2_2 : wd2.w2 = pb.broad.wideSplit (Nat.add j 1) m 2)
    (h0e : ds0.e = Nat.sub j 1)
    (h0c : (ds0.c1, ds0.c21, ds0.c221, ds0.c2221, ds0.c2222) = AggregatePrefix.getComp AggregatePrefix.values pb (Nat.sub j 1) h' m)
    (h0a0 : ds0.alt0 = AggregatePrefix.getAlt AggregatePrefix.values pb (Nat.sub j 1) h' m 0)
    (h0a1 : ds0.alt1 = AggregatePrefix.getAlt AggregatePrefix.values pb (Nat.sub j 1) h' m 1)
    (h0a2 : ds0.alt2 = AggregatePrefix.getAlt AggregatePrefix.values pb (Nat.sub j 1) h' m 2)
    (h0pr : ds0.pr = pinPrices (Nat.sub j 1) m h')
    (h0p0 : ds0.pw0 = ⟨AggregatePrefix.perWindow AggregatePrefix.values pb (Nat.sub j 1) m h' 0, Nat.add (AggregatePrefix.perWindow AggregatePrefix.values pb (Nat.sub j 1) m h' 0).direct (AggregatePrefix.perWindow AggregatePrefix.values pb (Nat.sub j 1) m h' 0).delayed⟩)
    (h0p1 : ds0.pw1 = ⟨AggregatePrefix.perWindow AggregatePrefix.values pb (Nat.sub j 1) m h' 1, Nat.add (AggregatePrefix.perWindow AggregatePrefix.values pb (Nat.sub j 1) m h' 1).direct (AggregatePrefix.perWindow AggregatePrefix.values pb (Nat.sub j 1) m h' 1).delayed⟩)
    (h0p2 : ds0.pw2 = ⟨AggregatePrefix.perWindow AggregatePrefix.values pb (Nat.sub j 1) m h' 2, Nat.add (AggregatePrefix.perWindow AggregatePrefix.values pb (Nat.sub j 1) m h' 2).direct (AggregatePrefix.perWindow AggregatePrefix.values pb (Nat.sub j 1) m h' 2).delayed⟩)
    (h1e : ds1.e = j)
    (h1c : (ds1.c1, ds1.c21, ds1.c221, ds1.c2221, ds1.c2222) = AggregatePrefix.getComp AggregatePrefix.values pb j h' m)
    (h1a0 : ds1.alt0 = AggregatePrefix.getAlt AggregatePrefix.values pb j h' m 0)
    (h1a1 : ds1.alt1 = AggregatePrefix.getAlt AggregatePrefix.values pb j h' m 1)
    (h1a2 : ds1.alt2 = AggregatePrefix.getAlt AggregatePrefix.values pb j h' m 2)
    (h1pr : ds1.pr = pinPrices j m h')
    (h1p0 : ds1.pw0 = ⟨AggregatePrefix.perWindow AggregatePrefix.values pb j m h' 0, Nat.add (AggregatePrefix.perWindow AggregatePrefix.values pb j m h' 0).direct (AggregatePrefix.perWindow AggregatePrefix.values pb j m h' 0).delayed⟩)
    (h1p1 : ds1.pw1 = ⟨AggregatePrefix.perWindow AggregatePrefix.values pb j m h' 1, Nat.add (AggregatePrefix.perWindow AggregatePrefix.values pb j m h' 1).direct (AggregatePrefix.perWindow AggregatePrefix.values pb j m h' 1).delayed⟩)
    (h1p2 : ds1.pw2 = ⟨AggregatePrefix.perWindow AggregatePrefix.values pb j m h' 2, Nat.add (AggregatePrefix.perWindow AggregatePrefix.values pb j m h' 2).direct (AggregatePrefix.perWindow AggregatePrefix.values pb j m h' 2).delayed⟩)
    (h2e : ds2.e = Nat.add j 1)
    (h2c : (ds2.c1, ds2.c21, ds2.c221, ds2.c2221, ds2.c2222) = AggregatePrefix.getComp AggregatePrefix.values pb (Nat.add j 1) h' m)
    (h2a0 : ds2.alt0 = AggregatePrefix.getAlt AggregatePrefix.values pb (Nat.add j 1) h' m 0)
    (h2a1 : ds2.alt1 = AggregatePrefix.getAlt AggregatePrefix.values pb (Nat.add j 1) h' m 1)
    (h2a2 : ds2.alt2 = AggregatePrefix.getAlt AggregatePrefix.values pb (Nat.add j 1) h' m 2)
    (h2pr : ds2.pr = pinPrices (Nat.add j 1) m h')
    (h2p0 : ds2.pw0 = ⟨AggregatePrefix.perWindow AggregatePrefix.values pb (Nat.add j 1) m h' 0, Nat.add (AggregatePrefix.perWindow AggregatePrefix.values pb (Nat.add j 1) m h' 0).direct (AggregatePrefix.perWindow AggregatePrefix.values pb (Nat.add j 1) m h' 0).delayed⟩)
    (h2p1 : ds2.pw1 = ⟨AggregatePrefix.perWindow AggregatePrefix.values pb (Nat.add j 1) m h' 1, Nat.add (AggregatePrefix.perWindow AggregatePrefix.values pb (Nat.add j 1) m h' 1).direct (AggregatePrefix.perWindow AggregatePrefix.values pb (Nat.add j 1) m h' 1).delayed⟩)
    (h2p2 : ds2.pw2 = ⟨AggregatePrefix.perWindow AggregatePrefix.values pb (Nat.add j 1) m h' 2, Nat.add (AggregatePrefix.perWindow AggregatePrefix.values pb (Nat.add j 1) m h' 2).direct (AggregatePrefix.perWindow AggregatePrefix.values pb (Nat.add j 1) m h' 2).delayed⟩)
    (h : (let d2 := match use2 with | true => ds2 | false => ds1
          checkSingles01 pb.q x f (Nat.sub (Nat.shiftLeft 1 256) 1) (Nat.sub (Nat.shiftLeft 1 112) 1)
            (Nat.mul (Nat.add (Nat.mul d 11) a) 7) h' m wd0 wd1 ds0 ds1 &&
          checkPairs01AndTriples x f (Nat.sub (Nat.shiftLeft 1 256) 1)
            (Nat.mul (Nat.add (Nat.mul d 11) a) 3) use2 ds0 ds1 d2 &&
          (match use2 with
           | false => true
           | true =>
             checkSingles2 pb.q x f (Nat.sub (Nat.shiftLeft 1 256) 1) (Nat.sub (Nat.shiftLeft 1 112) 1)
               (Nat.mul (Nat.add (Nat.mul d 11) a) 7) h' m wd2 d2 &&
             checkPairs0212 x f (Nat.sub (Nat.shiftLeft 1 256) 1)
               (Nat.mul (Nat.add (Nat.mul d 11) a) 3) ds0 ds1 d2)) = true)
    (huse2_def : use2 = !Nat.beq j 36) :
    (buy x (AggregatePrefix.feesClean AggregatePrefix.values pb j (hitTab.get p) (hFromSlot m a) false m)
        (f.entries (slot p false) d a (hitTab.get p).length) &&
     if seesHead (hitTab.get p) then
       buy x (AggregatePrefix.feesClean AggregatePrefix.values pb j (hitTab.get p) (hFromSlot m a) true m)
         (f.entries (slot p true) d a (hitTab.get p).length)
     else true) = true := by
  have hhit : hitTab.get p = hitPatterns.getD p [] := by
    unfold hitTab; exact Tab.get_ofList [] 6 hitPatterns p (by omega)
  rw [hhit] at hcan ⊢
  have hd0 : j + 0 - 1 = Nat.sub j 1 := by change j + 0 - 1 = j - 1; omega
  have hd1 : j + 1 - 1 = j := by omega
  have hd2 : j + 2 - 1 = Nat.add j 1 := by change j + 2 - 1 = j + 1; omega
  cases use2 with
  | false =>
    dsimp only at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hS01, hP01⟩, _⟩ := h
    unfold checkSingles01 at hS01; simp only [Bool.and_eq_true] at hS01
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs_1, hs_2⟩, hs_16⟩, hs_17⟩, hs_26⟩, hs_27⟩, hs_36⟩, hs_37⟩, hs_41⟩, hs_42⟩, hs_45⟩, hs_46⟩ := hS01
    unfold checkPairs01AndTriples at hP01; simp only [Bool.and_eq_true] at hP01
    obtain ⟨⟨⟨⟨⟨⟨hP00, hP01'⟩, hP02⟩, hP10⟩, hP11⟩, hP12⟩, hP22⟩ := hP01
    have hp_6  := (Bool.and_eq_true_iff.mp (unwrap_p2 h0p0 h1p0 hP00)).1
    have hp_9  := (Bool.and_eq_true_iff.mp (unwrap_p2 h0p0 h1p1 hP01')).1
    have hp_12 := (Bool.and_eq_true_iff.mp (unwrap_p2 h0p0 h1p2 hP02)).1
    have hp_20 := (Bool.and_eq_true_iff.mp (unwrap_p2 h0p1 h1p0 hP10)).1
    have hp_23 := (Bool.and_eq_true_iff.mp (unwrap_p2 h0p1 h1p1 hP11)).1
    have hp_30 := (Bool.and_eq_true_iff.mp (unwrap_p2 h0p2 h1p0 hP12)).1
    have hp_33 := (Bool.and_eq_true_iff.mp (unwrap_p2 h0p2 h1p2 hP22)).1
    exact lt_52_split (P := fun q => canUse j (hitPatterns.getD q []) = true →
      (buy x (AggregatePrefix.feesClean AggregatePrefix.values pb j (hitPatterns.getD q []) (hFromSlot m a) false m)
        (f.entries (slot q false) d a (hitPatterns.getD q []).length) &&
       if seesHead (hitPatterns.getD q []) then
         buy x (AggregatePrefix.feesClean AggregatePrefix.values pb j (hitPatterns.getD q []) (hFromSlot m a) true m)
           (f.entries (slot q true) d a (hitPatterns.getD q []).length)
       else true) = true)
      (fun _ => goal_empty pb x j d m a f)
      (fun _ => goal_s01f hh_le hh_comm hd0 h0e h0c h0a0 h0pr hw0_0 hs_1)
      (fun _ => goal_s01c hh_le hh_comm hd0 h0e h0c h0a0 h0pr hw0_0 hs_2)
      (fun hc => contra_t3 hc huse2_def)
      (fun hc => contra_t3 hc huse2_def)
      (fun hc => contra_t3 hc huse2_def)
      (fun _ => goal_p01 hh_comm hd0 hd1 hp_6)
      (fun hc => contra_t3 hc huse2_def)
      (fun hc => contra_t3 hc huse2_def)
      (fun _ => goal_p01 hh_comm hd0 hd1 hp_9)
      (fun hc => contra_t3 hc huse2_def)
      (fun hc => contra_t3 hc huse2_def)
      (fun _ => goal_p01 hh_comm hd0 hd1 hp_12)
      (fun hc => contra_p2 hc huse2_def)
      (fun hc => contra_p2 hc huse2_def)
      (fun hc => contra_p2 hc huse2_def)
      (fun _ => goal_s01f hh_le hh_comm hd0 h0e h0c h0a1 h0pr hw0_1 hs_16)
      (fun _ => goal_s01c hh_le hh_comm hd0 h0e h0c h0a1 h0pr hw0_1 hs_17)
      (fun hc => contra_t3 hc huse2_def)
      (fun hc => contra_t3 hc huse2_def)
      (fun _ => goal_p01 hh_comm hd0 hd1 hp_20)
      (fun hc => contra_t3 hc huse2_def)
      (fun hc => contra_t3 hc huse2_def)
      (fun _ => goal_p01 hh_comm hd0 hd1 hp_23)
      (fun hc => contra_p2 hc huse2_def)
      (fun hc => contra_p2 hc huse2_def)
      (fun _ => goal_s01f hh_le hh_comm hd0 h0e h0c h0a2 h0pr hw0_2 hs_26)
      (fun _ => goal_s01c hh_le hh_comm hd0 h0e h0c h0a2 h0pr hw0_2 hs_27)
      (fun hc => contra_t3 hc huse2_def)
      (fun hc => contra_t3 hc huse2_def)
      (fun _ => goal_p01 hh_comm hd0 hd1 hp_30)
      (fun hc => contra_t3 hc huse2_def)
      (fun hc => contra_t3 hc huse2_def)
      (fun _ => goal_p01 hh_comm hd0 hd1 hp_33)
      (fun hc => contra_p2 hc huse2_def)
      (fun hc => contra_p2 hc huse2_def)
      (fun _ => goal_s01f hh_le hh_comm hd1 h1e h1c h1a0 h1pr hw1_0 hs_36)
      (fun _ => goal_s01c hh_le hh_comm hd1 h1e h1c h1a0 h1pr hw1_0 hs_37)
      (fun hc => contra_p2 hc huse2_def)
      (fun hc => contra_p2 hc huse2_def)
      (fun hc => contra_p2 hc huse2_def)
      (fun _ => goal_s01f hh_le hh_comm hd1 h1e h1c h1a1 h1pr hw1_1 hs_41)
      (fun _ => goal_s01c hh_le hh_comm hd1 h1e h1c h1a1 h1pr hw1_1 hs_42)
      (fun hc => contra_p2 hc huse2_def)
      (fun hc => contra_p2 hc huse2_def)
      (fun _ => goal_s01f hh_le hh_comm hd1 h1e h1c h1a2 h1pr hw1_2 hs_45)
      (fun _ => goal_s01c hh_le hh_comm hd1 h1e h1c h1a2 h1pr hw1_2 hs_46)
      (fun hc => contra_p2 hc huse2_def)
      (fun hc => contra_p2 hc huse2_def)
      (fun hc => contra_s2 hc huse2_def)
      (fun hc => contra_s2 hc huse2_def)
      (fun hc => contra_s2 hc huse2_def)
      p hp hcan
  | true =>
    dsimp only at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hS01, hP01⟩, ⟨hS2, hP2⟩⟩ := h
    unfold checkSingles01 at hS01; simp only [Bool.and_eq_true] at hS01
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs_1, hs_2⟩, hs_16⟩, hs_17⟩, hs_26⟩, hs_27⟩, hs_36⟩, hs_37⟩, hs_41⟩, hs_42⟩, hs_45⟩, hs_46⟩ := hS01
    unfold checkSingles2 at hS2; simp only [Bool.and_eq_true] at hS2
    obtain ⟨⟨⟨⟨⟨hs_49f, hs_49t⟩, hs_50f⟩, hs_50t⟩, hs_51f⟩, hs_51t⟩ := hS2
    unfold checkPairs01AndTriples at hP01; simp only [Bool.and_eq_true] at hP01
    obtain ⟨⟨⟨⟨⟨⟨hP00, hP01'⟩, hP02⟩, hP10⟩, hP11⟩, hP12⟩, hP22⟩ := hP01
    obtain ⟨hp_6, ht_345⟩   := Bool.and_eq_true_iff.mp (unwrap_p2 h0p0 h1p0 hP00)
    obtain ⟨hp_9, ht_78⟩    := Bool.and_eq_true_iff.mp (unwrap_p2 h0p0 h1p1 hP01')
    obtain ⟨hp_12, ht_1011⟩ := Bool.and_eq_true_iff.mp (unwrap_p2 h0p0 h1p2 hP02)
    obtain ⟨hp_20, ht_1819⟩ := Bool.and_eq_true_iff.mp (unwrap_p2 h0p1 h1p0 hP10)
    obtain ⟨hp_23, ht_2122⟩ := Bool.and_eq_true_iff.mp (unwrap_p2 h0p1 h1p1 hP11)
    obtain ⟨hp_30, ht_2829⟩ := Bool.and_eq_true_iff.mp (unwrap_p2 h0p2 h1p0 hP12)
    obtain ⟨hp_33, ht_3132⟩ := Bool.and_eq_true_iff.mp (unwrap_p2 h0p2 h1p2 hP22)
    simp only [Bool.and_eq_true] at ht_345 ht_78 ht_1011 ht_1819 ht_2122 ht_2829 ht_3132
    unfold checkPairs0212 at hP2; simp only [Bool.and_eq_true] at hP2
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp_13, hp_14⟩, hp_15⟩, hp_24⟩, hp_25⟩, hp_34⟩, hp_35⟩, hp_38⟩, hp_39⟩, hp_40⟩, hp_43⟩, hp_44⟩, hp_47⟩, hp_48⟩ := hP2
    exact lt_52_split (P := fun q => canUse j (hitPatterns.getD q []) = true →
      (buy x (AggregatePrefix.feesClean AggregatePrefix.values pb j (hitPatterns.getD q []) (hFromSlot m a) false m)
        (f.entries (slot q false) d a (hitPatterns.getD q []).length) &&
       if seesHead (hitPatterns.getD q []) then
         buy x (AggregatePrefix.feesClean AggregatePrefix.values pb j (hitPatterns.getD q []) (hFromSlot m a) true m)
           (f.entries (slot q true) d a (hitPatterns.getD q []).length)
       else true) = true)
      (fun _ => goal_empty pb x j d m a f)
      (fun _ => goal_s01f hh_le hh_comm hd0 h0e h0c h0a0 h0pr hw0_0 hs_1)
      (fun _ => goal_s01c hh_le hh_comm hd0 h0e h0c h0a0 h0pr hw0_0 hs_2)
      (fun _ => goal_t3 hh_comm hd0 hd1 hd2 h2p0 ht_345.1.1)
      (fun _ => goal_t3 hh_comm hd0 hd1 hd2 h2p1 ht_345.1.2)
      (fun _ => goal_t3 hh_comm hd0 hd1 hd2 h2p2 ht_345.2)
      (fun _ => goal_p01 hh_comm hd0 hd1 hp_6)
      (fun _ => goal_t3 hh_comm hd0 hd1 hd2 h2p0 ht_78.1)
      (fun _ => goal_t3 hh_comm hd0 hd1 hd2 h2p1 ht_78.2)
      (fun _ => goal_p01 hh_comm hd0 hd1 hp_9)
      (fun _ => goal_t3 hh_comm hd0 hd1 hd2 h2p0 ht_1011.1)
      (fun _ => goal_t3 hh_comm hd0 hd1 hd2 h2p2 ht_1011.2)
      (fun _ => goal_p01 hh_comm hd0 hd1 hp_12)
      (fun _ => goal_p2 hh_comm hd0 hd2 h0p0 h2p0 hp_13)
      (fun _ => goal_p2 hh_comm hd0 hd2 h0p0 h2p1 hp_14)
      (fun _ => goal_p2 hh_comm hd0 hd2 h0p0 h2p2 hp_15)
      (fun _ => goal_s01f hh_le hh_comm hd0 h0e h0c h0a1 h0pr hw0_1 hs_16)
      (fun _ => goal_s01c hh_le hh_comm hd0 h0e h0c h0a1 h0pr hw0_1 hs_17)
      (fun _ => goal_t3 hh_comm hd0 hd1 hd2 h2p0 ht_1819.1)
      (fun _ => goal_t3 hh_comm hd0 hd1 hd2 h2p1 ht_1819.2)
      (fun _ => goal_p01 hh_comm hd0 hd1 hp_20)
      (fun _ => goal_t3 hh_comm hd0 hd1 hd2 h2p0 ht_2122.1)
      (fun _ => goal_t3 hh_comm hd0 hd1 hd2 h2p1 ht_2122.2)
      (fun _ => goal_p01 hh_comm hd0 hd1 hp_23)
      (fun _ => goal_p2 hh_comm hd0 hd2 h0p1 h2p0 hp_24)
      (fun _ => goal_p2 hh_comm hd0 hd2 h0p1 h2p1 hp_25)
      (fun _ => goal_s01f hh_le hh_comm hd0 h0e h0c h0a2 h0pr hw0_2 hs_26)
      (fun _ => goal_s01c hh_le hh_comm hd0 h0e h0c h0a2 h0pr hw0_2 hs_27)
      (fun _ => goal_t3 hh_comm hd0 hd1 hd2 h2p0 ht_2829.1)
      (fun _ => goal_t3 hh_comm hd0 hd1 hd2 h2p2 ht_2829.2)
      (fun _ => goal_p01 hh_comm hd0 hd1 hp_30)
      (fun _ => goal_t3 hh_comm hd0 hd1 hd2 h2p0 ht_3132.1)
      (fun _ => goal_t3 hh_comm hd0 hd1 hd2 h2p2 ht_3132.2)
      (fun _ => goal_p01 hh_comm hd0 hd1 hp_33)
      (fun _ => goal_p2 hh_comm hd0 hd2 h0p2 h2p0 hp_34)
      (fun _ => goal_p2 hh_comm hd0 hd2 h0p2 h2p2 hp_35)
      (fun _ => goal_s01f hh_le hh_comm hd1 h1e h1c h1a0 h1pr hw1_0 hs_36)
      (fun _ => goal_s01c hh_le hh_comm hd1 h1e h1c h1a0 h1pr hw1_0 hs_37)
      (fun _ => goal_p2 hh_comm hd1 hd2 h1p0 h2p0 hp_38)
      (fun _ => goal_p2 hh_comm hd1 hd2 h1p0 h2p1 hp_39)
      (fun _ => goal_p2 hh_comm hd1 hd2 h1p0 h2p2 hp_40)
      (fun _ => goal_s01f hh_le hh_comm hd1 h1e h1c h1a1 h1pr hw1_1 hs_41)
      (fun _ => goal_s01c hh_le hh_comm hd1 h1e h1c h1a1 h1pr hw1_1 hs_42)
      (fun _ => goal_p2 hh_comm hd1 hd2 h1p1 h2p0 hp_43)
      (fun _ => goal_p2 hh_comm hd1 hd2 h1p1 h2p1 hp_44)
      (fun _ => goal_s01f hh_le hh_comm hd1 h1e h1c h1a2 h1pr hw1_2 hs_45)
      (fun _ => goal_s01c hh_le hh_comm hd1 h1e h1c h1a2 h1pr hw1_2 hs_46)
      (fun _ => goal_p2 hh_comm hd1 hd2 h1p2 h2p0 hp_47)
      (fun _ => goal_p2 hh_comm hd1 hd2 h1p2 h2p2 hp_48)
      (fun _ => goal_s2 hh_le hh_comm hd2 h2e h2c h2a0 h2pr hw2_0 hs_49f hs_49t)
      (fun _ => goal_s2 hh_le hh_comm hd2 h2e h2c h2a1 h2pr hw2_1 hs_50f hs_50t)
      (fun _ => goal_s2 hh_le hh_comm hd2 h2e h2c h2a2 h2pr hw2_2 hs_51f hs_51t)
      p hp hcan

theorem testAtA3_pat_sound (pb : AggregateDemand.Field) (x j d m a p : Nat) (f : Book)
    (hq5 : 5 ≤ pb.q) (hp : p < 52) (hcan : canUse j (hitTab.get p) = true)
    (h : testAtA3 pb x f (Nat.sub (Nat.shiftLeft 1 256) 1) (Nat.sub (Nat.shiftLeft 1 112) 1)
      d m (Nat.ble pb.q 79) (!Nat.beq j 36) (Nat.beq j 0)
      (mkDayNeeds pb.q (Nat.sub j 1) (Nat.sub (Nat.shiftLeft 1 64) 1) (packCaps64 pb.q 64) (packCaps64 pb.q 128) (packCaps64 pb.q 256) (Nat.ble pb.q 35))
      (mkDayNeeds pb.q j (Nat.sub (Nat.shiftLeft 1 64) 1) (packCaps64 pb.q 64) (packCaps64 pb.q 128) (packCaps64 pb.q 256) (Nat.ble pb.q 35))
      (mkDayNeeds pb.q (Nat.add j 1) (Nat.sub (Nat.shiftLeft 1 64) 1) (packCaps64 pb.q 64) (packCaps64 pb.q 128) (packCaps64 pb.q 256) (Nat.ble pb.q 35))
      (mkWideDayV3 pb.broad (Nat.sub j 1) m) (mkWideDayV3 pb.broad j m) (mkWideDayV3 pb.broad (Nat.add j 1) m) a = true) :
    (buy x (AggregatePrefix.feesClean AggregatePrefix.values pb j (hitTab.get p) (hFromSlot m a) false m)
        (f.entries (slot p false) d a (hitTab.get p).length) &&
     if seesHead (hitTab.get p) then
       buy x (AggregatePrefix.feesClean AggregatePrefix.values pb j (hitTab.get p) (hFromSlot m a) true m)
         (f.entries (slot p true) d a (hitTab.get p).length)
     else true) = true := by
  unfold testAtA3 at h
  simp only [bindN_eq] at h
  set h' := fmin m (hFromSlot m a)
  have hh_le : h' ≤ m := by rw [show h' = min m (hFromSlot m a) from fmin_eq _ _]; exact Nat.min_le_left _ _
  have hh_comm : fmin (hFromSlot m a) m = h' := by
    rw [show h' = fmin m (hFromSlot m a) from rfl, fmin_eq, fmin_eq, Nat.min_comm]
  have hds1 : (match Nat.beq j 0 with
      | true => mkDaySlotV3 pb (Nat.ble pb.q 79) (mkDayNeeds pb.q (Nat.sub j 1) (Nat.sub (Nat.shiftLeft 1 64) 1) (packCaps64 pb.q 64) (packCaps64 pb.q 128) (packCaps64 pb.q 256) (Nat.ble pb.q 35)) (mkWideDayV3 pb.broad (Nat.sub j 1) m) m h' (mkPinRow m h')
      | false => mkDaySlotV3 pb (Nat.ble pb.q 79) (mkDayNeeds pb.q j (Nat.sub (Nat.shiftLeft 1 64) 1) (packCaps64 pb.q 64) (packCaps64 pb.q 128) (packCaps64 pb.q 256) (Nat.ble pb.q 35)) (mkWideDayV3 pb.broad j m) m h' (mkPinRow m h')) =
      mkDaySlotV3 pb (Nat.ble pb.q 79) (mkDayNeeds pb.q j (Nat.sub (Nat.shiftLeft 1 64) 1) (packCaps64 pb.q 64) (packCaps64 pb.q 128) (packCaps64 pb.q 256) (Nat.ble pb.q 35)) (mkWideDayV3 pb.broad j m) m h' (mkPinRow m h') :=
    match_beq_zero j (fun e => mkDaySlotV3 pb (Nat.ble pb.q 79) (mkDayNeeds pb.q e (Nat.sub (Nat.shiftLeft 1 64) 1) (packCaps64 pb.q 64) (packCaps64 pb.q 128) (packCaps64 pb.q 256) (Nat.ble pb.q 35)) (mkWideDayV3 pb.broad e m) m h' (mkPinRow m h'))
  rw [hds1] at h
  obtain ⟨_, _, hw0_0, hw0_1, hw0_2, _, _, _⟩ := mkWideDayV3_spec pb.broad (Nat.sub j 1) m
  obtain ⟨_, _, hw1_0, hw1_1, hw1_2, _, _, _⟩ := mkWideDayV3_spec pb.broad j m
  obtain ⟨_, _, hw2_0, hw2_1, hw2_2, _, _, _⟩ := mkWideDayV3_spec pb.broad (Nat.add j 1) m
  obtain ⟨h0e, h0c, h0a0, h0a1, h0a2, h0pr, h0p0, h0p1, h0p2⟩ := mkDaySlotV3_spec pb (Nat.sub j 1) m h' hq5 hh_le
  obtain ⟨h1e, h1c, h1a0, h1a1, h1a2, h1pr, h1p0, h1p1, h1p2⟩ := mkDaySlotV3_spec pb j m h' hq5 hh_le
  obtain ⟨h2e, h2c, h2a0, h2a1, h2a2, h2pr, h2p0, h2p1, h2p2⟩ := mkDaySlotV3_spec pb (Nat.add j 1) m h' hq5 hh_le
  exact testAtA3_pat_sound_aux pb x j d m a p h' f (!Nat.beq j 36) hh_le hh_comm hp hcan _ _ _ _ _ _
    hw0_0 hw0_1 hw0_2 hw1_0 hw1_1 hw1_2 hw2_0 hw2_1 hw2_2
    h0e h0c h0a0 h0a1 h0a2 h0pr h0p0 h0p1 h0p2
    h1e h1c h1a0 h1a1 h1a2 h1pr h1p0 h1p1 h1p2
    h2e h2c h2a0 h2a1 h2a2 h2pr h2p0 h2p1 h2p2 h rfl

theorem testBookV3_sound {D : AggregateDemand.Geometry} {b : AggregateMoment.Band} {j : Nat}
    {f : Book} {ds qs : List Nat}
    (h : testBookV3 D b j f ds qs = true)
    {d : Nat} (hd : d ∈ ds) {qs' : List Nat} (hqs : ∀ k ∈ qs', k ∈ qs) :
    AggregatePrefix.region D b j f d qs' = true := by
  unfold testBookV3 at h
  simp only [bindN_eq] at h
  unfold AggregatePrefix.region AggregateGeometry.byLoss
  rw [List.all_eq_true]
  intro k hk
  rw [bindN_eq, bindN_eq]
  have hk_in : k ∈ qs := hqs k hk
  have hk_ok := List.all_eq_true.mp h k hk_in
  unfold testAtK3 at hk_ok
  simp only [bindN_eq] at hk_ok
  set q := max 5 k
  set x := Nat.sub q b.shift
  set pb := D q
  cases hq5b : Nat.ble 5 pb.q with
  | false => rw [hq5b] at hk_ok; cases hk_ok
  | true =>
    have hq5 : 5 ≤ pb.q := Nat.ble_eq.mp hq5b
    rw [hq5b] at hk_ok
    have hd_ok := List.all_eq_true.mp hk_ok d hd
    unfold testAtD3 at hd_ok
    simp only [bindN_eq] at hd_ok
    set m := fmax 2 (Nat.sub pb.q d)
    have hdn1 : (match Nat.beq j 0 with
        | true => mkDayNeeds pb.q (Nat.sub j 1) (Nat.sub (Nat.shiftLeft 1 64) 1) (packCaps64 pb.q 64) (packCaps64 pb.q 128) (packCaps64 pb.q 256) (Nat.ble pb.q 35)
        | false => mkDayNeeds pb.q j (Nat.sub (Nat.shiftLeft 1 64) 1) (packCaps64 pb.q 64) (packCaps64 pb.q 128) (packCaps64 pb.q 256) (Nat.ble pb.q 35)) =
        mkDayNeeds pb.q j (Nat.sub (Nat.shiftLeft 1 64) 1) (packCaps64 pb.q 64) (packCaps64 pb.q 128) (packCaps64 pb.q 256) (Nat.ble pb.q 35) :=
      match_beq_zero j (fun e => mkDayNeeds pb.q e (Nat.sub (Nat.shiftLeft 1 64) 1) (packCaps64 pb.q 64) (packCaps64 pb.q 128) (packCaps64 pb.q 256) (Nat.ble pb.q 35))
    have hwd1 : (match Nat.beq j 0 with
        | true => mkWideDayV3 pb.broad (Nat.sub j 1) m
        | false => mkWideDayV3 pb.broad j m) = mkWideDayV3 pb.broad j m :=
      match_beq_zero j (fun e => mkWideDayV3 pb.broad e m)
    rw [hdn1, hwd1] at hd_ok
    rw [List.all_eq_true]
    intro p hp
    have hp52 : p < 52 := List.mem_range.mp hp
    dsimp only
    split
    · next hcan =>
      rw [List.all_eq_true]
      intro a ha
      have ha_raw := List.all_eq_true.mp hd_ok a ha
      have ha_ok : testAtA3 pb x f (Nat.sub (Nat.shiftLeft 1 256) 1) (Nat.sub (Nat.shiftLeft 1 112) 1)
          d m (Nat.ble pb.q 79) (!Nat.beq j 36) (Nat.beq j 0)
          (mkDayNeeds pb.q (Nat.sub j 1) (Nat.sub (Nat.shiftLeft 1 64) 1) (packCaps64 pb.q 64) (packCaps64 pb.q 128) (packCaps64 pb.q 256) (Nat.ble pb.q 35))
          (mkDayNeeds pb.q j (Nat.sub (Nat.shiftLeft 1 64) 1) (packCaps64 pb.q 64) (packCaps64 pb.q 128) (packCaps64 pb.q 256) (Nat.ble pb.q 35))
          (mkDayNeeds pb.q (Nat.add j 1) (Nat.sub (Nat.shiftLeft 1 64) 1) (packCaps64 pb.q 64) (packCaps64 pb.q 128) (packCaps64 pb.q 256) (Nat.ble pb.q 35))
          (mkWideDayV3 pb.broad (Nat.sub j 1) m) (mkWideDayV3 pb.broad j m) (mkWideDayV3 pb.broad (Nat.add j 1) m) a = true := by
        cases hu : (!Nat.beq j 36) with
        | true => rw [hu] at ha_raw; exact ha_raw
        | false =>
          rw [hu] at ha_raw
          unfold testAtA3 at ha_raw ⊢
          simp only [bindN_eq] at ha_raw ⊢
          exact ha_raw
      have hpat := testAtA3_pat_sound pb x j d m a p f hq5 hp52 hcan ha_ok
      have hchg : ∀ v, AggregatePrefix.charges AggregatePrefix.values pb j p d a v =
          AggregatePrefix.feesClean AggregatePrefix.values pb j (hitTab.get p) (hFromSlot m a) v m := by
        intro v; unfold AggregatePrefix.charges; rw [bindN_eq, bindN_eq]
      rw [hchg false]
      cases hsees : seesHead (hitTab.get p) with
      | false =>
        simp only [hsees, Bool.and_true, Bool.false_eq_true, ↓reduceIte] at hpat ⊢
        exact hpat
      | true =>
        simp only [hsees, ↓reduceIte] at hpat ⊢
        rw [hchg true]
        exact hpat
    · rfl

theorem testBookV3_original {D : AggregateDemand.Geometry} {b : AggregateMoment.Band} {j : Nat}
    {f : Book} {ds qs : List Nat}
    (h : testBookV3 D b j f ds qs = true)
    {d : Nat} (hd : d ∈ ds) {qs' : List Nat} (hqs : ∀ k ∈ qs', k ∈ qs) :
    AggregateDemand.region D b j f d qs' = true :=
  AggregatePrefix.original (testBookV3_sound h hd hqs)

theorem testBooksV3_sound {D : AggregateDemand.Geometry} {b : AggregateMoment.Band}
    {books : List (Nat × Book)} {ds qs : List Nat}
    (h : testBooksV3 D b books ds qs = true)
    {j : Nat} {f : Book} (hjf : (j, f) ∈ books)
    {d : Nat} (hd : d ∈ ds) {qs' : List Nat} (hqs : ∀ k ∈ qs', k ∈ qs) :
    AggregatePrefix.region D b j f d qs' = true :=
  testBookV3_sound (List.all_eq_true.mp h (j, f) hjf) hd hqs

theorem testBooksV3_original {D : AggregateDemand.Geometry} {b : AggregateMoment.Band}
    {books : List (Nat × Book)} {ds qs : List Nat}
    (h : testBooksV3 D b books ds qs = true)
    {j : Nat} {f : Book} (hjf : (j, f) ∈ books)
    {d : Nat} (hd : d ∈ ds) {qs' : List Nat} (hqs : ∀ k ∈ qs', k ∈ qs) :
    AggregateDemand.region D b j f d qs' = true :=
  AggregatePrefix.original (testBooksV3_sound h hjf hd hqs)

theorem testFive_of_book {D : AggregateDemand.Geometry} {b : AggregateMoment.Band} {j : Nat}
    {f : Book} {qs : List Nat}
    (h : testBookV3 D b j f [0, 1, 2, 3, 4] qs = true)
    {qs' : List Nat} (hqs : ∀ k ∈ qs', k ∈ qs) :
    ((AggregatePrefix.region D b j f 0 qs' &&
      AggregatePrefix.region D b j f 1 qs') &&
     ((AggregatePrefix.region D b j f 2 qs' &&
       AggregatePrefix.region D b j f 3 qs') &&
      AggregatePrefix.region D b j f 4 qs')) = true := by
  have h0 := testBookV3_sound h (List.Mem.head _) hqs
  have h1 := testBookV3_sound h (List.Mem.tail _ (List.Mem.head _)) hqs
  have h2 := testBookV3_sound h (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) hqs
  have h3 := testBookV3_sound h (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) hqs
  have h4 := testBookV3_sound h (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) hqs
  rw [h0, h1, h2, h3, h4]; rfl

theorem testFive_of_books {D : AggregateDemand.Geometry} {b : AggregateMoment.Band}
    {books : List (Nat × Book)} {qs : List Nat}
    (h : testBooksV3 D b books [0, 1, 2, 3, 4] qs = true)
    {j : Nat} {f : Book} (hjf : (j, f) ∈ books)
    {qs' : List Nat} (hqs : ∀ k ∈ qs', k ∈ qs) :
    ((AggregatePrefix.region D b j f 0 qs' &&
      AggregatePrefix.region D b j f 1 qs') &&
     ((AggregatePrefix.region D b j f 2 qs' &&
       AggregatePrefix.region D b j f 3 qs') &&
      AggregatePrefix.region D b j f 4 qs')) = true :=
  testFive_of_book (List.all_eq_true.mp h (j, f) hjf) hqs

end PackedLossV3

namespace FirstBandV3
open ShrincsGolfCandidate.M_ac7a6ce3c51b6faf
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.Window A156.RowsClosed.WindowGeom A156.RowsClosed.BridgeStrip
open A156.RowsClosed.WindowSound4
open ShrincsGolfCandidate.M_b380035546dec2a5 ShrincsGolfCandidate.M_8a6cd662e3d1aaf5
open AggregateCurve AggregateRatesBook AggregateGeometry
open PackedLossV3 (DaySlotV3 WideDayV3 PinRow Prefix2 ChargeT mkWideDayV3 mkWideDayV3_spec
  mkDaySlotFrom mkPinRow mkPinRow_spec mkSingleBillV3 checkSingleV3 checkSingles01 checkSingles2
  checkPairs01AndTriples checkPairs0212 withPrefix2 check2W check3W check2W_sound check3W_sound offerW3_sound
  chooseWide_eq buy_empty_true)

private theorem withPrefix2_eq' (c0 c1 : Charges) (k : Prefix2 → Bool) :
    withPrefix2 ⟨c0, Nat.add c0.direct c0.delayed⟩ ⟨c1, Nat.add c1.direct c1.delayed⟩ k =
    k ⟨(accumulate [c0, c1]).pref, (accumulate [c0, c1]).direct,
       (accumulate [c0, c1]).compact, (accumulate [c0, c1]).wide⟩ := by
  have h1 : withPrefix2 ⟨c0, Nat.add c0.direct c0.delayed⟩ ⟨c1, Nat.add c1.direct c1.delayed⟩ k =
      k ⟨PackedLossV3.divQ192 (Nat.mul c0.broad c1.broad),
         Nat.mul c0.direct c1.direct,
         Nat.mul (Nat.add c0.direct c0.delayed) (Nat.add c1.direct c1.delayed),
         PackedLossV3.divQ192 (Nat.add (Nat.mul c0.remaining (Nat.add c1.direct c1.delayed)) (Nat.mul c0.broad c1.remaining))⟩ := by
    unfold withPrefix2; rw [bindN_eq, bindN_eq, bindN_eq]
  have hacc : accumulate [c0, c1] =
      ⟨PackedLossV3.divQ192 (Nat.mul c0.broad c1.broad),
       Nat.mul c0.direct c1.direct,
       Nat.mul (Nat.add c0.direct c0.delayed) (Nat.add c1.direct c1.delayed),
       PackedLossV3.divQ192 (Nat.add (Nat.mul c0.remaining (Nat.add c1.direct c1.delayed)) (Nat.mul c0.broad c1.remaining))⟩ := by
    have h1' : accumulate [c0] = ⟨c0.broad, c0.direct, c0.direct + c0.delayed, c0.remaining⟩ := by
      unfold accumulate Bill.add Bill.initial
      simp only [List.foldl_cons, List.foldl_nil, Nat.one_mul, Nat.zero_mul, Nat.zero_add]
      have hq : ∀ n, divCeil (Q192 * n) Q192 = n := by
        intro n; unfold divCeil Q192
        have hpos : 0 < 2 ^ 192 := Nat.two_pow_pos 192
        have heq : 2 ^ 192 * n + 2 ^ 192 - 1 = (2 ^ 192 - 1) + 2 ^ 192 * n := by omega
        rw [heq, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
      rw [hq, hq]
    have hstep : accumulate [c0, c1] = Bill.add (accumulate [c0]) c1 := rfl
    rw [hstep, h1']; unfold Bill.add; simp only [PackedLossV3.divQ192_eq]; rfl
  have h2 : ∀ (b : Bill),
      b = ⟨PackedLossV3.divQ192 (Nat.mul c0.broad c1.broad),
           Nat.mul c0.direct c1.direct,
           Nat.mul (Nat.add c0.direct c0.delayed) (Nat.add c1.direct c1.delayed),
           PackedLossV3.divQ192 (Nat.add (Nat.mul c0.remaining (Nat.add c1.direct c1.delayed)) (Nat.mul c0.broad c1.remaining))⟩ →
      k ⟨PackedLossV3.divQ192 (Nat.mul c0.broad c1.broad),
         Nat.mul c0.direct c1.direct,
         Nat.mul (Nat.add c0.direct c0.delayed) (Nat.add c1.direct c1.delayed),
         PackedLossV3.divQ192 (Nat.add (Nat.mul c0.remaining (Nat.add c1.direct c1.delayed)) (Nat.mul c0.broad c1.remaining))⟩ =
      k ⟨b.pref, b.direct, b.compact, b.wide⟩ := by rintro b rfl; rfl
  exact h1.trans (h2 (accumulate [c0, c1]) hacc)

private theorem match_beq_zero' {α : Type} (j : Nat) (f : Nat → α) :
    (match Nat.beq j 0 with | true => f (Nat.sub j 1) | false => f j) = f j := by cases j <;> rfl

private theorem canUse_use2' {j : Nat} {hs : List Hit}
    (ht : ∃ t ∈ hs, t.offset = 2) (hc : canUse j hs = true) : (!Nat.beq j 36) = true := by
  rcases ht with ⟨t, ht, hoff⟩; unfold canUse at hc
  cases hj : Nat.beq j 36 with
  | false => rfl
  | true => rw [hj] at hc; have h1 := List.all_eq_true.mp hc t ht; rw [hoff] at h1; cases h1

private theorem refinePair_0' (e : Nat) : refinePair e 0 false = Nat.ble e 35 := by
  apply Bool.eq_iff_iff.mpr; simp [refinePair, Nat.ble_eq]
private theorem refinePair_1' (e : Nat) : refinePair e 1 false = false := by
  apply Bool.eq_iff_iff.mpr; simp [refinePair]
private theorem refinePair_2f' (e : Nat) : refinePair e 2 false = Nat.ble e 35 := by
  apply Bool.eq_iff_iff.mpr; simp [refinePair, Nat.ble_eq]
private theorem refinePair_2t' (e : Nat) : refinePair e 2 true = false := by
  apply Bool.eq_iff_iff.mpr; simp [refinePair]

private theorem singleBillV3_eq' (c1 c21 c221 c2221 c2222 : Nat) (pr : PinPrices)
    (all altVal e h m mode off : Nat) (fine : Bool) :
    mkSingleBillV3 c1 c21 c221 c2221 c2222 pr all altVal e h m mode off fine =
    (let xVal := c2222
     let choose := fine && decide (e ≤ 27)
     let alt := if choose then altVal else 0
     let keep := choose && decide (h < m ∧ off ≤ 1 ∧ alt ≤ fmin xVal all * 2)
     let deep := if keep then alt else fmin (if choose then fmin xVal alt else xVal) all
     let rem := if fine then deep else fmin c2221 all
     ({ one := immOne mode c1, two := immTwo mode c21 + cTwo fine mode c221 pr,
        three := cThree fine mode pr, rem := rem, deep := deep, keep := keep } : SingletonBill)) := by
  unfold mkSingleBillV3
  have h27 : Nat.ble e 27 = decide (e ≤ 27) := by apply Bool.eq_iff_iff.mpr; simp [Nat.ble_eq]
  dsimp only; rw [h27]
  cases fine <;> cases decide (e ≤ 27) <;>
    simp only [Bool.and_false, Bool.and_true, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  have hk : (Nat.blt h m && Nat.ble off 1 && Nat.ble altVal (Nat.mul (fmin c2222 all) 2)) =
      decide (h < m ∧ off ≤ 1 ∧ altVal ≤ fmin c2222 all * 2) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, decide_eq_true_eq]
    change (h < m ∧ off ≤ 1) ∧ altVal ≤ fmin c2222 all * 2 ↔ _; simp [and_assoc]
  rw [hk]; cases decide (h < m ∧ off ≤ 1 ∧ altVal ≤ fmin c2222 all * 2) <;> rfl

def mkFirstSlotV3 (pb : CertifiedPriceBook) (wd : WideDayV3) (m h : Nat) (row : PinRow) : DaySlotV3 :=
  let e := wd.e
  let comp := pb.getComp e h m
  let pr := match Nat.blt e 28 with | true => row.prEarly | false => pinPrices e m h
  mkDaySlotFrom e comp.1 comp.2.1 comp.2.2.1 comp.2.2.2.1 comp.2.2.2.2
    (pb.getAlt e h m 0) (pb.getAlt e h m 1) (pb.getAlt e h m 2)
    pr wd.w0 wd.w1 wd.w2

private theorem mkFirstSlotV3_spec_aux (pb : CertifiedPriceBook) (e m h : Nat)
    (wd : WideDayV3) (row : PinRow)
    (hwe : wd.e = e)
    (hw0 : wd.w0 = pb.reverseWide e m 0) (hw1 : wd.w1 = pb.reverseWide e m 1) (hw2 : wd.w2 = pb.reverseWide e m 2)
    (hprEarly : row.prEarly = ⟨deeperPins m h [4, 8], deeperPins m h [4, 4, 4], deeperPins m h [4, 4, 8]⟩) :
    let ds := mkFirstSlotV3 pb wd m h row
    ds.e = e ∧
    (ds.c1, ds.c21, ds.c221, ds.c2221, ds.c2222) = pb.getComp e h m ∧
    ds.alt0 = pb.getAlt e h m 0 ∧ ds.alt1 = pb.getAlt e h m 1 ∧ ds.alt2 = pb.getAlt e h m 2 ∧
    ds.pr = pinPrices e m h ∧
    ds.pw0 = ⟨pb.perWindow e m h 0, Nat.add (pb.perWindow e m h 0).direct (pb.perWindow e m h 0).delayed⟩ ∧
    ds.pw1 = ⟨pb.perWindow e m h 1, Nat.add (pb.perWindow e m h 1).direct (pb.perWindow e m h 1).delayed⟩ ∧
    ds.pw2 = ⟨pb.perWindow e m h 2, Nat.add (pb.perWindow e m h 2).direct (pb.perWindow e m h 2).delayed⟩ := by
  have hpr_eq : (match Nat.blt e 28 with | true => row.prEarly | false => pinPrices e m h) = pinPrices e m h := by
    by_cases hlt : e < 28
    · rw [show Nat.blt e 28 = true from Nat.blt_eq.mpr hlt, hprEarly]; unfold pinPrices; rw [if_pos (by omega : e ≤ 27)]
    · have hbf : Nat.blt e 28 = false := by cases hb : Nat.blt e 28; rfl; exact absurd (Nat.blt_eq.mp hb) hlt
      rw [hbf]
  dsimp only; unfold mkFirstSlotV3 mkDaySlotFrom; dsimp only
  rw [hwe, hw0, hw1, hw2, hpr_eq, bindN_eq, bindN_eq, bindN_eq, bindN_eq, bindN_eq, bindN_eq]
  dsimp only
  have hpw : ∀ mode, pb.perWindow e m h mode =
      ⟨jointImmediate mode (pb.getComp e h m).1 (pb.getComp e h m).2.1,
       (pb.getComp e h m).2.2.1, (pb.getComp e h m).2.2.2.1, pb.reverseWide e m mode⟩ := fun _ => rfl
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · rw [hpw 0]
  · rw [hpw 1]
  · rw [hpw 2]

private theorem checkFirstSingle_sound {pb : CertifiedPriceBook} {x : Nat} {f : Book}
    {row d a h m mode off e all altVal : Nat} {ds : DaySlotV3} {fine : Bool}
    (hm : h ≤ m) (he : ds.e = e)
    (hcomp : (ds.c1, ds.c21, ds.c221, ds.c2221, ds.c2222) = pb.getComp e h m)
    (halt : altVal = pb.getAlt e h m mode)
    (hpr : ds.pr = pinPrices e m h)
    (hall : all = pb.wideSplit e m mode)
    (hok : checkSingleV3 pb.q x f (Nat.sub (Nat.shiftLeft 1 256) 1) (Nat.sub (Nat.shiftLeft 1 112) 1)
      (f.pointers.get row) (Nat.mul (Nat.add (Nat.mul d 11) a) 7) h m mode off all altVal ds fine = true) :
    buy x (pb.singleFees e h m mode off fine) (f.entries row d a 1) = true := by
  unfold checkSingleV3 at hok
  have h1 := offerW3_sound hok
  rw [he, hall, chooseWide_eq] at h1
  have hmin : fmin m h = h := by rw [fmin_eq]; omega
  have hsb : mkSingleBillV3 ds.c1 ds.c21 ds.c221 ds.c2221 ds.c2222 ds.pr
      (pb.wideSplit e m mode) altVal e h m mode off fine = pb.singletonBill e h m mode off fine := by
    rw [singleBillV3_eq']; unfold CertifiedPriceBook.singletonBill; dsimp only
    simp only [hmin, ← hcomp, ← halt, ← hpr]
  rw [hsb] at h1; unfold CertifiedPriceBook.singleFees; dsimp only; exact h1

def checkFirstAtA3 (pb : CertifiedPriceBook) (x : Nat) (f : Book)
    (m256 m112 d m : Nat) (use2 same01 : Bool) (wd0 wd1 wd2 : WideDayV3) (a : Nat) : Bool :=
  bindN (fmin m (hFromSlot m a)) fun h =>
  bindN (Nat.add (Nat.mul d 11) a) fun slotIdx =>
  bindN (Nat.mul slotIdx 3) fun k3 =>
  bindN (Nat.mul slotIdx 7) fun k7 =>
  let row := mkPinRow m h
  let ds0 := mkFirstSlotV3 pb wd0 m h row
  let ds1 := match same01 with | true => ds0 | false => mkFirstSlotV3 pb wd1 m h row
  let ds2 := match use2 with | true => mkFirstSlotV3 pb wd2 m h row | false => ds1
  checkSingles01 pb.q x f m256 m112 k7 h m wd0 wd1 ds0 ds1 &&
  checkPairs01AndTriples x f m256 k3 use2 ds0 ds1 ds2 &&
  (match use2 with
   | false => true
   | true =>
     checkSingles2 pb.q x f m256 m112 k7 h m wd2 ds2 &&
     checkPairs0212 x f m256 k3 ds0 ds1 ds2)

def checkFirstAtD3 (pb : CertifiedPriceBook) (x : Nat) (f : Book)
    (m256 m112 e0 e1 e2 : Nat) (use2 same01 : Bool) (d : Nat) : Bool :=
  bindN (fmax 2 (Nat.sub pb.q d)) fun m =>
  let wd0 := mkWideDayV3 pb e0 m
  let wd1 := match same01 with | true => wd0 | false => mkWideDayV3 pb e1 m
  let wd2 := match use2 with | true => mkWideDayV3 pb e2 m | false => wd1
  (List.range 11).all (checkFirstAtA3 pb x f m256 m112 d m use2 same01 wd0 wd1 wd2)

def checkFirstAtK3 (D : AggregateGeometry.Geometry) (b : AggregateMoment.Band) (f : Book)
    (m256 m112 e0 e1 e2 : Nat) (use2 same01 : Bool) (ds : List Nat) (k : Nat) : Bool :=
  bindN (max 5 k) fun q =>
  bindN (Nat.sub q b.shift) fun x =>
  ds.all (checkFirstAtD3 (D q) x f m256 m112 e0 e1 e2 use2 same01)

def checkBook (D : AggregateGeometry.Geometry) (b : AggregateMoment.Band) (j : Nat) (f : Book)
    (ds : List Nat) : Bool :=
  bindN (Nat.sub (Nat.shiftLeft 1 256) 1) fun m256 =>
  bindN (Nat.sub (Nat.shiftLeft 1 112) 1) fun m112 =>
  bindN (Nat.sub j 1) fun e0 =>
  bindN j fun e1 =>
  bindN (Nat.add j 1) fun e2 =>
  let use2 := !Nat.beq j 36
  let same01 := Nat.beq j 0
  b.indices.all (checkFirstAtK3 D b f m256 m112 e0 e1 e2 use2 same01 ds)

def checkBooks (D : AggregateGeometry.Geometry) (b : AggregateMoment.Band)
    (books : List (Nat × Book)) (ds : List Nat) : Bool :=
  books.all fun jf => checkBook D b jf.1 jf.2 ds

private theorem lt_52_splitF {P : Nat → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15) (h16 : P 16) (h17 : P 17) (h18 : P 18) (h19 : P 19) (h20 : P 20) (h21 : P 21) (h22 : P 22) (h23 : P 23) (h24 : P 24) (h25 : P 25) (h26 : P 26) (h27 : P 27) (h28 : P 28) (h29 : P 29) (h30 : P 30) (h31 : P 31) (h32 : P 32) (h33 : P 33) (h34 : P 34) (h35 : P 35) (h36 : P 36) (h37 : P 37) (h38 : P 38) (h39 : P 39) (h40 : P 40) (h41 : P 41) (h42 : P 42) (h43 : P 43) (h44 : P 44) (h45 : P 45) (h46 : P 46) (h47 : P 47) (h48 : P 48) (h49 : P 49) (h50 : P 50) (h51 : P 51) : ∀ p, p < 52 → P p := by
  intro p hp
  match p with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5
  | 6 => exact h6
  | 7 => exact h7
  | 8 => exact h8
  | 9 => exact h9
  | 10 => exact h10
  | 11 => exact h11
  | 12 => exact h12
  | 13 => exact h13
  | 14 => exact h14
  | 15 => exact h15
  | 16 => exact h16
  | 17 => exact h17
  | 18 => exact h18
  | 19 => exact h19
  | 20 => exact h20
  | 21 => exact h21
  | 22 => exact h22
  | 23 => exact h23
  | 24 => exact h24
  | 25 => exact h25
  | 26 => exact h26
  | 27 => exact h27
  | 28 => exact h28
  | 29 => exact h29
  | 30 => exact h30
  | 31 => exact h31
  | 32 => exact h32
  | 33 => exact h33
  | 34 => exact h34
  | 35 => exact h35
  | 36 => exact h36
  | 37 => exact h37
  | 38 => exact h38
  | 39 => exact h39
  | 40 => exact h40
  | 41 => exact h41
  | 42 => exact h42
  | 43 => exact h43
  | 44 => exact h44
  | 45 => exact h45
  | 46 => exact h46
  | 47 => exact h47
  | 48 => exact h48
  | 49 => exact h49
  | 50 => exact h50
  | 51 => exact h51
  | _ + 52 => omega

private theorem unwrap_p2F {c0 c1 : ChargeT} {c0' c1' : Charges} {k : Prefix2 → Bool}
    (h0 : c0 = ⟨c0', Nat.add c0'.direct c0'.delayed⟩)
    (h1 : c1 = ⟨c1', Nat.add c1'.direct c1'.delayed⟩)
    (h : withPrefix2 c0 c1 k = true) :
    k ⟨(accumulate [c0', c1']).pref, (accumulate [c0', c1']).direct,
       (accumulate [c0', c1']).compact, (accumulate [c0', c1']).wide⟩ = true := by
  rw [h0, h1, withPrefix2_eq'] at h; exact h

private theorem goal_emptyF (pb : CertifiedPriceBook) (x j d m a : Nat) (f : Book) :
    (buy x (pb.feesClean j [] (hFromSlot m a) false m) (f.entries 0 d a 0) && true) = true := by
  change (buy x [⟨0, 0, 0, Q192, 0⟩] (f.entries 0 d a 0) && true) = true
  rw [buy_empty_true]; rfl

private theorem goal_s01fF {pb : CertifiedPriceBook} {x j d m a h' e row mode off all altVal : Nat}
    {f : Book} {ds : DaySlotV3}
    (hh_le : h' ≤ m) (hh_comm : fmin (hFromSlot m a) m = h') (hd : j + off - 1 = e)
    (he : ds.e = e) (hc : (ds.c1, ds.c21, ds.c221, ds.c2221, ds.c2222) = pb.getComp e h' m)
    (ha : altVal = pb.getAlt e h' m mode) (hpr : ds.pr = pinPrices e m h')
    (hw : all = pb.wideSplit e m mode)
    (hs : checkSingleV3 pb.q x f (Nat.sub (Nat.shiftLeft 1 256) 1) (Nat.sub (Nat.shiftLeft 1 112) 1)
      (f.pointers.get row) (Nat.mul (Nat.add (Nat.mul d 11) a) 7) h' m mode off all altVal ds (Nat.ble ds.e 35) = true) :
    (buy x (pb.feesClean j [⟨off, mode, 0⟩] (hFromSlot m a) false m) (f.entries row d a 1) && true) = true := by
  change (buy x (pb.singleFees (j + off - 1) (fmin (hFromSlot m a) m) m mode off (refinePair (j + off - 1) 0 false)) (f.entries row d a 1) && true) = true
  rw [Bool.and_true, hd, hh_comm, refinePair_0']
  rw [he] at hs
  exact checkFirstSingle_sound hh_le he hc ha hpr hw hs

private theorem goal_s01cF {pb : CertifiedPriceBook} {x j d m a h' e row mode off all altVal : Nat}
    {f : Book} {ds : DaySlotV3}
    (hh_le : h' ≤ m) (hh_comm : fmin (hFromSlot m a) m = h') (hd : j + off - 1 = e)
    (he : ds.e = e) (hc : (ds.c1, ds.c21, ds.c221, ds.c2221, ds.c2222) = pb.getComp e h' m)
    (ha : altVal = pb.getAlt e h' m mode) (hpr : ds.pr = pinPrices e m h')
    (hw : all = pb.wideSplit e m mode)
    (hs : checkSingleV3 pb.q x f (Nat.sub (Nat.shiftLeft 1 256) 1) (Nat.sub (Nat.shiftLeft 1 112) 1)
      (f.pointers.get row) (Nat.mul (Nat.add (Nat.mul d 11) a) 7) h' m mode off all altVal ds false = true) :
    (buy x (pb.feesClean j [⟨off, mode, 1⟩] (hFromSlot m a) false m) (f.entries row d a 1) && true) = true := by
  change (buy x (pb.singleFees (j + off - 1) (fmin (hFromSlot m a) m) m mode off (refinePair (j + off - 1) 1 false)) (f.entries row d a 1) && true) = true
  rw [Bool.and_true, hd, hh_comm, refinePair_1']
  exact checkFirstSingle_sound hh_le he hc ha hpr hw hs

private theorem goal_s2F {pb : CertifiedPriceBook} {x j d m a h' e rowf rowt mode all altVal : Nat}
    {f : Book} {ds : DaySlotV3}
    (hh_le : h' ≤ m) (hh_comm : fmin (hFromSlot m a) m = h') (hd : j + 2 - 1 = e)
    (he : ds.e = e) (hc : (ds.c1, ds.c21, ds.c221, ds.c2221, ds.c2222) = pb.getComp e h' m)
    (ha : altVal = pb.getAlt e h' m mode) (hpr : ds.pr = pinPrices e m h')
    (hw : all = pb.wideSplit e m mode)
    (hsf : checkSingleV3 pb.q x f (Nat.sub (Nat.shiftLeft 1 256) 1) (Nat.sub (Nat.shiftLeft 1 112) 1)
      (f.pointers.get rowf) (Nat.mul (Nat.add (Nat.mul d 11) a) 7) h' m mode 2 all altVal ds (Nat.ble ds.e 35) = true)
    (hst : checkSingleV3 pb.q x f (Nat.sub (Nat.shiftLeft 1 256) 1) (Nat.sub (Nat.shiftLeft 1 112) 1)
      (f.pointers.get rowt) (Nat.mul (Nat.add (Nat.mul d 11) a) 7) h' m mode 2 all altVal ds false = true) :
    (buy x (pb.feesClean j [⟨2, mode, 2⟩] (hFromSlot m a) false m) (f.entries rowf d a 1) &&
     buy x (pb.feesClean j [⟨2, mode, 2⟩] (hFromSlot m a) true m) (f.entries rowt d a 1)) = true := by
  change (buy x (pb.singleFees (j + 2 - 1) (fmin (hFromSlot m a) m) m mode 2 (refinePair (j + 2 - 1) 2 false)) (f.entries rowf d a 1) &&
          buy x (pb.singleFees (j + 2 - 1) (fmin (hFromSlot m a) m) m mode 2 (refinePair (j + 2 - 1) 2 true)) (f.entries rowt d a 1)) = true
  rw [Bool.and_eq_true, hd, hh_comm, refinePair_2f', refinePair_2t']
  rw [he] at hsf
  exact ⟨checkFirstSingle_sound hh_le he hc ha hpr hw hsf, checkFirstSingle_sound hh_le he hc ha hpr hw hst⟩

private theorem goal_p01F {pb : CertifiedPriceBook} {x j d m a h' e0 e1 row m0 m1 : Nat} {f : Book}
    (hh_comm : fmin (hFromSlot m a) m = h') (hd0 : j + 0 - 1 = e0) (hd1 : j + 1 - 1 = e1)
    (hp : check2W x f (Nat.sub (Nat.shiftLeft 1 256) 1) (f.pointers.get row) (Nat.mul (Nat.add (Nat.mul d 11) a) 3)
      ⟨(accumulate [pb.perWindow e0 m h' m0, pb.perWindow e1 m h' m1]).pref,
       (accumulate [pb.perWindow e0 m h' m0, pb.perWindow e1 m h' m1]).direct,
       (accumulate [pb.perWindow e0 m h' m0, pb.perWindow e1 m h' m1]).compact,
       (accumulate [pb.perWindow e0 m h' m0, pb.perWindow e1 m h' m1]).wide⟩ = true) :
    (buy x (pb.feesClean j [⟨0, m0, 2⟩, ⟨1, m1, 2⟩] (hFromSlot m a) false m) (f.entries row d a 2) && true) = true := by
  change (buy x (manyFees [pb.perWindow (j + 0 - 1) m (fmin (hFromSlot m a) m) m0, pb.perWindow (j + 1 - 1) m (fmin (hFromSlot m a) m) m1]) (f.entries row d a 2) && true) = true
  rw [Bool.and_true, hh_comm, hd0, hd1]
  exact check2W_sound rfl hp

private theorem goal_p2F {pb : CertifiedPriceBook} {x j d m a h' e0 e2 row o0 m0 m2 : Nat} {f : Book} {c0 c2 : ChargeT}
    (hh_comm : fmin (hFromSlot m a) m = h') (hd0 : j + o0 - 1 = e0) (hd2 : j + 2 - 1 = e2)
    (hc0 : c0 = ⟨pb.perWindow e0 m h' m0, Nat.add (pb.perWindow e0 m h' m0).direct (pb.perWindow e0 m h' m0).delayed⟩)
    (hc2 : c2 = ⟨pb.perWindow e2 m h' m2, Nat.add (pb.perWindow e2 m h' m2).direct (pb.perWindow e2 m h' m2).delayed⟩)
    (hp : withPrefix2 c0 c2 (check2W x f (Nat.sub (Nat.shiftLeft 1 256) 1) (f.pointers.get row) (Nat.mul (Nat.add (Nat.mul d 11) a) 3)) = true) :
    (buy x (pb.feesClean j [⟨o0, m0, 2⟩, ⟨2, m2, 2⟩] (hFromSlot m a) false m) (f.entries row d a 2) && true) = true := by
  have hp' := unwrap_p2F hc0 hc2 hp
  change (buy x (manyFees [pb.perWindow (j + o0 - 1) m (fmin (hFromSlot m a) m) m0, pb.perWindow (j + 2 - 1) m (fmin (hFromSlot m a) m) m2]) (f.entries row d a 2) && true) = true
  rw [Bool.and_true, hh_comm, hd0, hd2]
  exact check2W_sound rfl hp'

private theorem goal_t3F {pb : CertifiedPriceBook} {x j d m a h' e0 e1 e2 row m0 m1 m2 : Nat} {f : Book} {c2 : ChargeT}
    (hh_comm : fmin (hFromSlot m a) m = h') (hd0 : j + 0 - 1 = e0) (hd1 : j + 1 - 1 = e1) (hd2 : j + 2 - 1 = e2)
    (hc2 : c2 = ⟨pb.perWindow e2 m h' m2, Nat.add (pb.perWindow e2 m h' m2).direct (pb.perWindow e2 m h' m2).delayed⟩)
    (hp : check3W x f (Nat.sub (Nat.shiftLeft 1 256) 1) (f.pointers.get row) (Nat.mul (Nat.add (Nat.mul d 11) a) 3)
      ⟨(accumulate [pb.perWindow e0 m h' m0, pb.perWindow e1 m h' m1]).pref,
       (accumulate [pb.perWindow e0 m h' m0, pb.perWindow e1 m h' m1]).direct,
       (accumulate [pb.perWindow e0 m h' m0, pb.perWindow e1 m h' m1]).compact,
       (accumulate [pb.perWindow e0 m h' m0, pb.perWindow e1 m h' m1]).wide⟩ c2 = true) :
    (buy x (pb.feesClean j [⟨0, m0, 2⟩, ⟨1, m1, 2⟩, ⟨2, m2, 2⟩] (hFromSlot m a) false m) (f.entries row d a 3) && true) = true := by
  change (buy x (manyFees [pb.perWindow (j + 0 - 1) m (fmin (hFromSlot m a) m) m0, pb.perWindow (j + 1 - 1) m (fmin (hFromSlot m a) m) m1, pb.perWindow (j + 2 - 1) m (fmin (hFromSlot m a) m) m2]) (f.entries row d a 3) && true) = true
  rw [Bool.and_true, hh_comm, hd0, hd1, hd2]
  exact check3W_sound rfl hc2 hp

private theorem contra_s2F {j m2 : Nat} {P : Prop}
    (hc : canUse j [⟨2, m2, 2⟩] = true) (hf : false = !Nat.beq j 36) : P := by
  have := hf.trans (canUse_use2' ⟨⟨2, m2, 2⟩, List.Mem.head _, rfl⟩ hc); cases this

private theorem contra_p2F {j o0 m0 m2 : Nat} {P : Prop}
    (hc : canUse j [⟨o0, m0, 2⟩, ⟨2, m2, 2⟩] = true) (hf : false = !Nat.beq j 36) : P := by
  have := hf.trans (canUse_use2' ⟨⟨2, m2, 2⟩, by simp, rfl⟩ hc); cases this

private theorem contra_t3F {j o0 m0 o1 m1 m2 : Nat} {P : Prop}
    (hc : canUse j [⟨o0, m0, 2⟩, ⟨o1, m1, 2⟩, ⟨2, m2, 2⟩] = true) (hf : false = !Nat.beq j 36) : P := by
  have := hf.trans (canUse_use2' ⟨⟨2, m2, 2⟩, by simp, rfl⟩ hc); cases this

private theorem firstAtA3_pat_sound_aux (pb : CertifiedPriceBook) (x j d m a p h' : Nat) (f : Book)
    (use2 : Bool)
    (hh_le : h' ≤ m) (hh_comm : fmin (hFromSlot m a) m = h')
    (hp : p < 52) (hcan : canUse j (hitTab.get p) = true)
    (wd0 wd1 wd2 : WideDayV3) (ds0 ds1 ds2 : DaySlotV3)
    (hw0_0 : wd0.w0 = pb.wideSplit (Nat.sub j 1) m 0)
    (hw0_1 : wd0.w1 = pb.wideSplit (Nat.sub j 1) m 1)
    (hw0_2 : wd0.w2 = pb.wideSplit (Nat.sub j 1) m 2)
    (hw1_0 : wd1.w0 = pb.wideSplit j m 0)
    (hw1_1 : wd1.w1 = pb.wideSplit j m 1)
    (hw1_2 : wd1.w2 = pb.wideSplit j m 2)
    (hw2_0 : wd2.w0 = pb.wideSplit (Nat.add j 1) m 0)
    (hw2_1 : wd2.w1 = pb.wideSplit (Nat.add j 1) m 1)
    (hw2_2 : wd2.w2 = pb.wideSplit (Nat.add j 1) m 2)
    (h0e : ds0.e = Nat.sub j 1)
    (h0c : (ds0.c1, ds0.c21, ds0.c221, ds0.c2221, ds0.c2222) = pb.getComp (Nat.sub j 1) h' m)
    (h0a0 : ds0.alt0 = pb.getAlt (Nat.sub j 1) h' m 0)
    (h0a1 : ds0.alt1 = pb.getAlt (Nat.sub j 1) h' m 1)
    (h0a2 : ds0.alt2 = pb.getAlt (Nat.sub j 1) h' m 2)
    (h0pr : ds0.pr = pinPrices (Nat.sub j 1) m h')
    (h0p0 : ds0.pw0 = ⟨pb.perWindow (Nat.sub j 1) m h' 0, Nat.add (pb.perWindow (Nat.sub j 1) m h' 0).direct (pb.perWindow (Nat.sub j 1) m h' 0).delayed⟩)
    (h0p1 : ds0.pw1 = ⟨pb.perWindow (Nat.sub j 1) m h' 1, Nat.add (pb.perWindow (Nat.sub j 1) m h' 1).direct (pb.perWindow (Nat.sub j 1) m h' 1).delayed⟩)
    (h0p2 : ds0.pw2 = ⟨pb.perWindow (Nat.sub j 1) m h' 2, Nat.add (pb.perWindow (Nat.sub j 1) m h' 2).direct (pb.perWindow (Nat.sub j 1) m h' 2).delayed⟩)
    (h1e : ds1.e = j)
    (h1c : (ds1.c1, ds1.c21, ds1.c221, ds1.c2221, ds1.c2222) = pb.getComp j h' m)
    (h1a0 : ds1.alt0 = pb.getAlt j h' m 0)
    (h1a1 : ds1.alt1 = pb.getAlt j h' m 1)
    (h1a2 : ds1.alt2 = pb.getAlt j h' m 2)
    (h1pr : ds1.pr = pinPrices j m h')
    (h1p0 : ds1.pw0 = ⟨pb.perWindow j m h' 0, Nat.add (pb.perWindow j m h' 0).direct (pb.perWindow j m h' 0).delayed⟩)
    (h1p1 : ds1.pw1 = ⟨pb.perWindow j m h' 1, Nat.add (pb.perWindow j m h' 1).direct (pb.perWindow j m h' 1).delayed⟩)
    (h1p2 : ds1.pw2 = ⟨pb.perWindow j m h' 2, Nat.add (pb.perWindow j m h' 2).direct (pb.perWindow j m h' 2).delayed⟩)
    (h2e : ds2.e = Nat.add j 1)
    (h2c : (ds2.c1, ds2.c21, ds2.c221, ds2.c2221, ds2.c2222) = pb.getComp (Nat.add j 1) h' m)
    (h2a0 : ds2.alt0 = pb.getAlt (Nat.add j 1) h' m 0)
    (h2a1 : ds2.alt1 = pb.getAlt (Nat.add j 1) h' m 1)
    (h2a2 : ds2.alt2 = pb.getAlt (Nat.add j 1) h' m 2)
    (h2pr : ds2.pr = pinPrices (Nat.add j 1) m h')
    (h2p0 : ds2.pw0 = ⟨pb.perWindow (Nat.add j 1) m h' 0, Nat.add (pb.perWindow (Nat.add j 1) m h' 0).direct (pb.perWindow (Nat.add j 1) m h' 0).delayed⟩)
    (h2p1 : ds2.pw1 = ⟨pb.perWindow (Nat.add j 1) m h' 1, Nat.add (pb.perWindow (Nat.add j 1) m h' 1).direct (pb.perWindow (Nat.add j 1) m h' 1).delayed⟩)
    (h2p2 : ds2.pw2 = ⟨pb.perWindow (Nat.add j 1) m h' 2, Nat.add (pb.perWindow (Nat.add j 1) m h' 2).direct (pb.perWindow (Nat.add j 1) m h' 2).delayed⟩)
    (h : (let d2 := match use2 with | true => ds2 | false => ds1
          checkSingles01 pb.q x f (Nat.sub (Nat.shiftLeft 1 256) 1) (Nat.sub (Nat.shiftLeft 1 112) 1)
            (Nat.mul (Nat.add (Nat.mul d 11) a) 7) h' m wd0 wd1 ds0 ds1 &&
          checkPairs01AndTriples x f (Nat.sub (Nat.shiftLeft 1 256) 1)
            (Nat.mul (Nat.add (Nat.mul d 11) a) 3) use2 ds0 ds1 d2 &&
          (match use2 with
           | false => true
           | true =>
             checkSingles2 pb.q x f (Nat.sub (Nat.shiftLeft 1 256) 1) (Nat.sub (Nat.shiftLeft 1 112) 1)
               (Nat.mul (Nat.add (Nat.mul d 11) a) 7) h' m wd2 d2 &&
             checkPairs0212 x f (Nat.sub (Nat.shiftLeft 1 256) 1)
               (Nat.mul (Nat.add (Nat.mul d 11) a) 3) ds0 ds1 d2)) = true)
    (huse2_def : use2 = !Nat.beq j 36) :
    (buy x (pb.feesClean j (hitTab.get p) (hFromSlot m a) false m)
        (f.entries (slot p false) d a (hitTab.get p).length) &&
     if seesHead (hitTab.get p) then
       buy x (pb.feesClean j (hitTab.get p) (hFromSlot m a) true m)
         (f.entries (slot p true) d a (hitTab.get p).length)
     else true) = true := by
  have hhit : hitTab.get p = hitPatterns.getD p [] := by
    unfold hitTab; exact Tab.get_ofList [] 6 hitPatterns p (by omega)
  rw [hhit] at hcan ⊢
  have hd0 : j + 0 - 1 = Nat.sub j 1 := by change j + 0 - 1 = j - 1; omega
  have hd1 : j + 1 - 1 = j := by omega
  have hd2 : j + 2 - 1 = Nat.add j 1 := by change j + 2 - 1 = j + 1; omega
  cases use2 with
  | false =>
    dsimp only at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hS01, hP01⟩, _⟩ := h
    unfold checkSingles01 at hS01; simp only [Bool.and_eq_true] at hS01
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs_1, hs_2⟩, hs_16⟩, hs_17⟩, hs_26⟩, hs_27⟩, hs_36⟩, hs_37⟩, hs_41⟩, hs_42⟩, hs_45⟩, hs_46⟩ := hS01
    unfold checkPairs01AndTriples at hP01; simp only [Bool.and_eq_true] at hP01
    obtain ⟨⟨⟨⟨⟨⟨hP00, hP01'⟩, hP02⟩, hP10⟩, hP11⟩, hP12⟩, hP22⟩ := hP01
    have hp_6  := (Bool.and_eq_true_iff.mp (unwrap_p2F h0p0 h1p0 hP00)).1
    have hp_9  := (Bool.and_eq_true_iff.mp (unwrap_p2F h0p0 h1p1 hP01')).1
    have hp_12 := (Bool.and_eq_true_iff.mp (unwrap_p2F h0p0 h1p2 hP02)).1
    have hp_20 := (Bool.and_eq_true_iff.mp (unwrap_p2F h0p1 h1p0 hP10)).1
    have hp_23 := (Bool.and_eq_true_iff.mp (unwrap_p2F h0p1 h1p1 hP11)).1
    have hp_30 := (Bool.and_eq_true_iff.mp (unwrap_p2F h0p2 h1p0 hP12)).1
    have hp_33 := (Bool.and_eq_true_iff.mp (unwrap_p2F h0p2 h1p2 hP22)).1
    exact lt_52_splitF (P := fun q => canUse j (hitPatterns.getD q []) = true →
      (buy x (pb.feesClean j (hitPatterns.getD q []) (hFromSlot m a) false m)
        (f.entries (slot q false) d a (hitPatterns.getD q []).length) &&
       if seesHead (hitPatterns.getD q []) then
         buy x (pb.feesClean j (hitPatterns.getD q []) (hFromSlot m a) true m)
           (f.entries (slot q true) d a (hitPatterns.getD q []).length)
       else true) = true)
      (fun _ => goal_emptyF pb x j d m a f)
      (fun _ => goal_s01fF hh_le hh_comm hd0 h0e h0c h0a0 h0pr hw0_0 hs_1)
      (fun _ => goal_s01cF hh_le hh_comm hd0 h0e h0c h0a0 h0pr hw0_0 hs_2)
      (fun hc => contra_t3F hc huse2_def)
      (fun hc => contra_t3F hc huse2_def)
      (fun hc => contra_t3F hc huse2_def)
      (fun _ => goal_p01F hh_comm hd0 hd1 hp_6)
      (fun hc => contra_t3F hc huse2_def)
      (fun hc => contra_t3F hc huse2_def)
      (fun _ => goal_p01F hh_comm hd0 hd1 hp_9)
      (fun hc => contra_t3F hc huse2_def)
      (fun hc => contra_t3F hc huse2_def)
      (fun _ => goal_p01F hh_comm hd0 hd1 hp_12)
      (fun hc => contra_p2F hc huse2_def)
      (fun hc => contra_p2F hc huse2_def)
      (fun hc => contra_p2F hc huse2_def)
      (fun _ => goal_s01fF hh_le hh_comm hd0 h0e h0c h0a1 h0pr hw0_1 hs_16)
      (fun _ => goal_s01cF hh_le hh_comm hd0 h0e h0c h0a1 h0pr hw0_1 hs_17)
      (fun hc => contra_t3F hc huse2_def)
      (fun hc => contra_t3F hc huse2_def)
      (fun _ => goal_p01F hh_comm hd0 hd1 hp_20)
      (fun hc => contra_t3F hc huse2_def)
      (fun hc => contra_t3F hc huse2_def)
      (fun _ => goal_p01F hh_comm hd0 hd1 hp_23)
      (fun hc => contra_p2F hc huse2_def)
      (fun hc => contra_p2F hc huse2_def)
      (fun _ => goal_s01fF hh_le hh_comm hd0 h0e h0c h0a2 h0pr hw0_2 hs_26)
      (fun _ => goal_s01cF hh_le hh_comm hd0 h0e h0c h0a2 h0pr hw0_2 hs_27)
      (fun hc => contra_t3F hc huse2_def)
      (fun hc => contra_t3F hc huse2_def)
      (fun _ => goal_p01F hh_comm hd0 hd1 hp_30)
      (fun hc => contra_t3F hc huse2_def)
      (fun hc => contra_t3F hc huse2_def)
      (fun _ => goal_p01F hh_comm hd0 hd1 hp_33)
      (fun hc => contra_p2F hc huse2_def)
      (fun hc => contra_p2F hc huse2_def)
      (fun _ => goal_s01fF hh_le hh_comm hd1 h1e h1c h1a0 h1pr hw1_0 hs_36)
      (fun _ => goal_s01cF hh_le hh_comm hd1 h1e h1c h1a0 h1pr hw1_0 hs_37)
      (fun hc => contra_p2F hc huse2_def)
      (fun hc => contra_p2F hc huse2_def)
      (fun hc => contra_p2F hc huse2_def)
      (fun _ => goal_s01fF hh_le hh_comm hd1 h1e h1c h1a1 h1pr hw1_1 hs_41)
      (fun _ => goal_s01cF hh_le hh_comm hd1 h1e h1c h1a1 h1pr hw1_1 hs_42)
      (fun hc => contra_p2F hc huse2_def)
      (fun hc => contra_p2F hc huse2_def)
      (fun _ => goal_s01fF hh_le hh_comm hd1 h1e h1c h1a2 h1pr hw1_2 hs_45)
      (fun _ => goal_s01cF hh_le hh_comm hd1 h1e h1c h1a2 h1pr hw1_2 hs_46)
      (fun hc => contra_p2F hc huse2_def)
      (fun hc => contra_p2F hc huse2_def)
      (fun hc => contra_s2F hc huse2_def)
      (fun hc => contra_s2F hc huse2_def)
      (fun hc => contra_s2F hc huse2_def)
      p hp hcan
  | true =>
    dsimp only at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hS01, hP01⟩, ⟨hS2, hP2⟩⟩ := h
    unfold checkSingles01 at hS01; simp only [Bool.and_eq_true] at hS01
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs_1, hs_2⟩, hs_16⟩, hs_17⟩, hs_26⟩, hs_27⟩, hs_36⟩, hs_37⟩, hs_41⟩, hs_42⟩, hs_45⟩, hs_46⟩ := hS01
    unfold checkSingles2 at hS2; simp only [Bool.and_eq_true] at hS2
    obtain ⟨⟨⟨⟨⟨hs_49f, hs_49t⟩, hs_50f⟩, hs_50t⟩, hs_51f⟩, hs_51t⟩ := hS2
    unfold checkPairs01AndTriples at hP01; simp only [Bool.and_eq_true] at hP01
    obtain ⟨⟨⟨⟨⟨⟨hP00, hP01'⟩, hP02⟩, hP10⟩, hP11⟩, hP12⟩, hP22⟩ := hP01
    obtain ⟨hp_6, ht_345⟩   := Bool.and_eq_true_iff.mp (unwrap_p2F h0p0 h1p0 hP00)
    obtain ⟨hp_9, ht_78⟩    := Bool.and_eq_true_iff.mp (unwrap_p2F h0p0 h1p1 hP01')
    obtain ⟨hp_12, ht_1011⟩ := Bool.and_eq_true_iff.mp (unwrap_p2F h0p0 h1p2 hP02)
    obtain ⟨hp_20, ht_1819⟩ := Bool.and_eq_true_iff.mp (unwrap_p2F h0p1 h1p0 hP10)
    obtain ⟨hp_23, ht_2122⟩ := Bool.and_eq_true_iff.mp (unwrap_p2F h0p1 h1p1 hP11)
    obtain ⟨hp_30, ht_2829⟩ := Bool.and_eq_true_iff.mp (unwrap_p2F h0p2 h1p0 hP12)
    obtain ⟨hp_33, ht_3132⟩ := Bool.and_eq_true_iff.mp (unwrap_p2F h0p2 h1p2 hP22)
    simp only [Bool.and_eq_true] at ht_345 ht_78 ht_1011 ht_1819 ht_2122 ht_2829 ht_3132
    unfold checkPairs0212 at hP2; simp only [Bool.and_eq_true] at hP2
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp_13, hp_14⟩, hp_15⟩, hp_24⟩, hp_25⟩, hp_34⟩, hp_35⟩, hp_38⟩, hp_39⟩, hp_40⟩, hp_43⟩, hp_44⟩, hp_47⟩, hp_48⟩ := hP2
    exact lt_52_splitF (P := fun q => canUse j (hitPatterns.getD q []) = true →
      (buy x (pb.feesClean j (hitPatterns.getD q []) (hFromSlot m a) false m)
        (f.entries (slot q false) d a (hitPatterns.getD q []).length) &&
       if seesHead (hitPatterns.getD q []) then
         buy x (pb.feesClean j (hitPatterns.getD q []) (hFromSlot m a) true m)
           (f.entries (slot q true) d a (hitPatterns.getD q []).length)
       else true) = true)
      (fun _ => goal_emptyF pb x j d m a f)
      (fun _ => goal_s01fF hh_le hh_comm hd0 h0e h0c h0a0 h0pr hw0_0 hs_1)
      (fun _ => goal_s01cF hh_le hh_comm hd0 h0e h0c h0a0 h0pr hw0_0 hs_2)
      (fun _ => goal_t3F hh_comm hd0 hd1 hd2 h2p0 ht_345.1.1)
      (fun _ => goal_t3F hh_comm hd0 hd1 hd2 h2p1 ht_345.1.2)
      (fun _ => goal_t3F hh_comm hd0 hd1 hd2 h2p2 ht_345.2)
      (fun _ => goal_p01F hh_comm hd0 hd1 hp_6)
      (fun _ => goal_t3F hh_comm hd0 hd1 hd2 h2p0 ht_78.1)
      (fun _ => goal_t3F hh_comm hd0 hd1 hd2 h2p1 ht_78.2)
      (fun _ => goal_p01F hh_comm hd0 hd1 hp_9)
      (fun _ => goal_t3F hh_comm hd0 hd1 hd2 h2p0 ht_1011.1)
      (fun _ => goal_t3F hh_comm hd0 hd1 hd2 h2p2 ht_1011.2)
      (fun _ => goal_p01F hh_comm hd0 hd1 hp_12)
      (fun _ => goal_p2F hh_comm hd0 hd2 h0p0 h2p0 hp_13)
      (fun _ => goal_p2F hh_comm hd0 hd2 h0p0 h2p1 hp_14)
      (fun _ => goal_p2F hh_comm hd0 hd2 h0p0 h2p2 hp_15)
      (fun _ => goal_s01fF hh_le hh_comm hd0 h0e h0c h0a1 h0pr hw0_1 hs_16)
      (fun _ => goal_s01cF hh_le hh_comm hd0 h0e h0c h0a1 h0pr hw0_1 hs_17)
      (fun _ => goal_t3F hh_comm hd0 hd1 hd2 h2p0 ht_1819.1)
      (fun _ => goal_t3F hh_comm hd0 hd1 hd2 h2p1 ht_1819.2)
      (fun _ => goal_p01F hh_comm hd0 hd1 hp_20)
      (fun _ => goal_t3F hh_comm hd0 hd1 hd2 h2p0 ht_2122.1)
      (fun _ => goal_t3F hh_comm hd0 hd1 hd2 h2p1 ht_2122.2)
      (fun _ => goal_p01F hh_comm hd0 hd1 hp_23)
      (fun _ => goal_p2F hh_comm hd0 hd2 h0p1 h2p0 hp_24)
      (fun _ => goal_p2F hh_comm hd0 hd2 h0p1 h2p1 hp_25)
      (fun _ => goal_s01fF hh_le hh_comm hd0 h0e h0c h0a2 h0pr hw0_2 hs_26)
      (fun _ => goal_s01cF hh_le hh_comm hd0 h0e h0c h0a2 h0pr hw0_2 hs_27)
      (fun _ => goal_t3F hh_comm hd0 hd1 hd2 h2p0 ht_2829.1)
      (fun _ => goal_t3F hh_comm hd0 hd1 hd2 h2p2 ht_2829.2)
      (fun _ => goal_p01F hh_comm hd0 hd1 hp_30)
      (fun _ => goal_t3F hh_comm hd0 hd1 hd2 h2p0 ht_3132.1)
      (fun _ => goal_t3F hh_comm hd0 hd1 hd2 h2p2 ht_3132.2)
      (fun _ => goal_p01F hh_comm hd0 hd1 hp_33)
      (fun _ => goal_p2F hh_comm hd0 hd2 h0p2 h2p0 hp_34)
      (fun _ => goal_p2F hh_comm hd0 hd2 h0p2 h2p2 hp_35)
      (fun _ => goal_s01fF hh_le hh_comm hd1 h1e h1c h1a0 h1pr hw1_0 hs_36)
      (fun _ => goal_s01cF hh_le hh_comm hd1 h1e h1c h1a0 h1pr hw1_0 hs_37)
      (fun _ => goal_p2F hh_comm hd1 hd2 h1p0 h2p0 hp_38)
      (fun _ => goal_p2F hh_comm hd1 hd2 h1p0 h2p1 hp_39)
      (fun _ => goal_p2F hh_comm hd1 hd2 h1p0 h2p2 hp_40)
      (fun _ => goal_s01fF hh_le hh_comm hd1 h1e h1c h1a1 h1pr hw1_1 hs_41)
      (fun _ => goal_s01cF hh_le hh_comm hd1 h1e h1c h1a1 h1pr hw1_1 hs_42)
      (fun _ => goal_p2F hh_comm hd1 hd2 h1p1 h2p0 hp_43)
      (fun _ => goal_p2F hh_comm hd1 hd2 h1p1 h2p1 hp_44)
      (fun _ => goal_s01fF hh_le hh_comm hd1 h1e h1c h1a2 h1pr hw1_2 hs_45)
      (fun _ => goal_s01cF hh_le hh_comm hd1 h1e h1c h1a2 h1pr hw1_2 hs_46)
      (fun _ => goal_p2F hh_comm hd1 hd2 h1p2 h2p0 hp_47)
      (fun _ => goal_p2F hh_comm hd1 hd2 h1p2 h2p2 hp_48)
      (fun _ => goal_s2F hh_le hh_comm hd2 h2e h2c h2a0 h2pr hw2_0 hs_49f hs_49t)
      (fun _ => goal_s2F hh_le hh_comm hd2 h2e h2c h2a1 h2pr hw2_1 hs_50f hs_50t)
      (fun _ => goal_s2F hh_le hh_comm hd2 h2e h2c h2a2 h2pr hw2_2 hs_51f hs_51t)
      p hp hcan

private theorem checkFirstAtA3_pat_sound (pb : CertifiedPriceBook) (x j d m a p : Nat) (f : Book)
    (hp : p < 52) (hcan : canUse j (hitTab.get p) = true)
    (h : checkFirstAtA3 pb x f (Nat.sub (Nat.shiftLeft 1 256) 1) (Nat.sub (Nat.shiftLeft 1 112) 1)
      d m (!Nat.beq j 36) (Nat.beq j 0)
      (mkWideDayV3 pb (Nat.sub j 1) m) (mkWideDayV3 pb j m) (mkWideDayV3 pb (Nat.add j 1) m) a = true) :
    (buy x (pb.feesClean j (hitTab.get p) (hFromSlot m a) false m) (f.entries (slot p false) d a (hitTab.get p).length) &&
     if seesHead (hitTab.get p) then
       buy x (pb.feesClean j (hitTab.get p) (hFromSlot m a) true m) (f.entries (slot p true) d a (hitTab.get p).length)
     else true) = true := by
  unfold checkFirstAtA3 at h; simp only [bindN_eq] at h
  set h' := fmin m (hFromSlot m a)
  have hh_le : h' ≤ m := by rw [show h' = min m (hFromSlot m a) from fmin_eq _ _]; exact Nat.min_le_left _ _
  have hh_comm : fmin (hFromSlot m a) m = h' := by rw [show h' = fmin m (hFromSlot m a) from rfl, fmin_eq, fmin_eq, Nat.min_comm]
  have hds1 : (match Nat.beq j 0 with
      | true => mkFirstSlotV3 pb (mkWideDayV3 pb (Nat.sub j 1) m) m h' (mkPinRow m h')
      | false => mkFirstSlotV3 pb (mkWideDayV3 pb j m) m h' (mkPinRow m h')) =
      mkFirstSlotV3 pb (mkWideDayV3 pb j m) m h' (mkPinRow m h') :=
    match_beq_zero' j (fun e => mkFirstSlotV3 pb (mkWideDayV3 pb e m) m h' (mkPinRow m h'))
  rw [hds1] at h
  obtain ⟨hw0e, _, hw0_0, hw0_1, hw0_2, hw0r0, hw0r1, hw0r2⟩ := mkWideDayV3_spec pb (Nat.sub j 1) m
  obtain ⟨hw1e, _, hw1_0, hw1_1, hw1_2, hw1r0, hw1r1, hw1r2⟩ := mkWideDayV3_spec pb j m
  obtain ⟨hw2e, _, hw2_0, hw2_1, hw2_2, hw2r0, hw2r1, hw2r2⟩ := mkWideDayV3_spec pb (Nat.add j 1) m
  obtain ⟨_, _, _, _, hpr⟩ := mkPinRow_spec m h' hh_le
  obtain ⟨h0e, h0c, h0a0, h0a1, h0a2, h0pr, h0p0, h0p1, h0p2⟩ := mkFirstSlotV3_spec_aux pb (Nat.sub j 1) m h' _ _ hw0e hw0r0 hw0r1 hw0r2 hpr
  obtain ⟨h1e, h1c, h1a0, h1a1, h1a2, h1pr, h1p0, h1p1, h1p2⟩ := mkFirstSlotV3_spec_aux pb j m h' _ _ hw1e hw1r0 hw1r1 hw1r2 hpr
  obtain ⟨h2e, h2c, h2a0, h2a1, h2a2, h2pr, h2p0, h2p1, h2p2⟩ := mkFirstSlotV3_spec_aux pb (Nat.add j 1) m h' _ _ hw2e hw2r0 hw2r1 hw2r2 hpr
  exact firstAtA3_pat_sound_aux pb x j d m a p h' f (!Nat.beq j 36) hh_le hh_comm hp hcan _ _ _ _ _ _
    hw0_0 hw0_1 hw0_2 hw1_0 hw1_1 hw1_2 hw2_0 hw2_1 hw2_2
    h0e h0c h0a0 h0a1 h0a2 h0pr h0p0 h0p1 h0p2
    h1e h1c h1a0 h1a1 h1a2 h1pr h1p0 h1p1 h1p2
    h2e h2c h2a0 h2a1 h2a2 h2pr h2p0 h2p1 h2p2 h rfl

theorem checkBook_sound {D : AggregateGeometry.Geometry} {b : AggregateMoment.Band} {j : Nat}
    {f : Book} {ds : List Nat} (h : checkBook D b j f ds = true)
    {d : Nat} (hd : d ∈ ds) : AggregateGeometry.check D b j f d = true := by
  unfold checkBook at h; simp only [bindN_eq] at h
  unfold AggregateGeometry.check AggregateGeometry.byLoss
  rw [List.all_eq_true]; intro k hk; rw [bindN_eq, bindN_eq]
  have hk_ok := List.all_eq_true.mp h k hk
  unfold checkFirstAtK3 at hk_ok; simp only [bindN_eq] at hk_ok
  have hd_ok := List.all_eq_true.mp hk_ok d hd
  unfold checkFirstAtD3 at hd_ok; simp only [bindN_eq] at hd_ok
  set q := max 5 k; set x := Nat.sub q b.shift; set pb := D q; set m := fmax 2 (Nat.sub pb.q d)
  have hwd1 : (match Nat.beq j 0 with | true => mkWideDayV3 pb (Nat.sub j 1) m | false => mkWideDayV3 pb j m) = mkWideDayV3 pb j m :=
    match_beq_zero' j (fun e => mkWideDayV3 pb e m)
  rw [hwd1] at hd_ok
  rw [List.all_eq_true]; intro p hp
  have hp52 : p < 52 := List.mem_range.mp hp
  dsimp only; split
  · next hcan =>
    rw [List.all_eq_true]; intro a ha
    have ha_raw := List.all_eq_true.mp hd_ok a ha
    have ha_ok : checkFirstAtA3 pb x f (Nat.sub (Nat.shiftLeft 1 256) 1) (Nat.sub (Nat.shiftLeft 1 112) 1)
        d m (!Nat.beq j 36) (Nat.beq j 0)
        (mkWideDayV3 pb (Nat.sub j 1) m) (mkWideDayV3 pb j m) (mkWideDayV3 pb (Nat.add j 1) m) a = true := by
      cases hu : (!Nat.beq j 36) with
      | true => rw [hu] at ha_raw; exact ha_raw
      | false => rw [hu] at ha_raw; unfold checkFirstAtA3 at ha_raw ⊢; simp only [bindN_eq] at ha_raw ⊢; exact ha_raw
    have hpat := checkFirstAtA3_pat_sound pb x j d m a p f hp52 hcan ha_ok
    have hchg : ∀ v, AggregateGeometry.charges pb j p d a v = pb.feesClean j (hitTab.get p) (hFromSlot m a) v m := by
      intro v; unfold AggregateGeometry.charges; rw [bindN_eq, bindN_eq]
    rw [hchg false]
    cases hsees : seesHead (hitTab.get p) with
    | false => simp only [hsees, Bool.and_true, Bool.false_eq_true, ↓reduceIte] at hpat ⊢; exact hpat
    | true => simp only [hsees, ↓reduceIte] at hpat ⊢; rw [hchg true]; exact hpat
  · rfl

theorem checkBooks_sound {D : AggregateGeometry.Geometry} {b : AggregateMoment.Band}
    {books : List (Nat × Book)} {ds : List Nat} (h : checkBooks D b books ds = true)
    {j : Nat} {f : Book} (hjf : (j, f) ∈ books) {d : Nat} (hd : d ∈ ds) :
    AggregateGeometry.check D b j f d = true :=
  checkBook_sound (List.all_eq_true.mp h (j, f) hjf) hd

end FirstBandV3

end
end
end ShrincsGolfCandidate.M_f1081aec281dd4d5
