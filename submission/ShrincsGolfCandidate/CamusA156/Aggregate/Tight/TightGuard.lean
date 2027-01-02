import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.AssemblyCaps
import ShrincsGolfCandidate.CamusA156.Aggregate.Tight.PanelTight16
import ShrincsGolfCandidate.CamusA156.Aggregate.Tight.PanelTight32
import ShrincsGolfCandidate.CamusA156.Aggregate.Tight.PanelTight64

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 25000

noncomputable section
namespace TightAggregate
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.Window A156.RowsClosed.WindowSound1
open A156.RowsClosed.RootCharge (rootFee)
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
open ShrincsGolfCandidate.M_45ad1de739daae36
open ShrincsGolfCandidate.M_5a0a278e1fc7e1e1
open ShrincsGolfCandidate.M_2daee235e8c9e93f
open ShrincsGolfCandidate.M_69c5c9e117fe512c
open ShrincsGolfCandidate.M_2f1a4316edc8af63
open ShrincsGolfCandidate.M_75ff112a10769850
open ShrincsGolfCandidate.M_0ac9c06207527726
open ShrincsGolfCandidate.M_e838ddc691ddff54
open AggregateRing AggregateRing.Strong AggregateMoment AggregateOffers AggregateRatesBook
open AggregatePanel AggregateCoins AggregateGuard AggregateAssembly AggregateCaps
open AggregateCurve (along)
open AggregateRoot (tagHot)
open AggregateFlow (days)
open AggregateDual (common)

namespace TightPanel

noncomputable def family (b : Band) : Owner → AggregatePanel.Family :=
  match b.start with
  | 0 => fun
    | .u16 => Panel16.prices0
    | .u32 => Panel32.prices0
    | .u64 => Panel64.prices0
  | 10 => fun
    | .u16 => Panel16.prices1
    | .u32 => Panel32.prices1
    | .u64 => Panel64.prices1
  | 17 => fun
    | .u16 => Panel16.prices2
    | .u32 => Panel32.prices2
    | .u64 => Panel64.prices2
  | 28 => fun
    | .u16 => Panel16.prices3
    | .u32 => Panel32.prices3
    | .u64 => Panel64.prices3
  | _ => AggregateTerminal.family b

noncomputable def price (b : Band) (u : Owner) : AggregateOffers.Curve :=
  panel b (width u) (family b u)

theorem sound {d : AggregateRing.Plan} (h : d ∈ scheme) (u : Owner) :
    Tracks d.band (fun q => untinted (width u) q rootFee) (price d.band u) := by
  simp only [scheme, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · cases u
    · exact certified (b := band0) (by decide +kernel) G16.correct (by decide) Panel16.paid0
    · exact certified (b := band0) (by decide +kernel) G32.correct (by decide) Panel32.paid0
    · exact certified (b := band0) (by decide +kernel) G64.correct (by decide) Panel64.paid0
  · cases u
    · exact certified (b := band1) (by decide +kernel) G16.correct (by decide) Panel16.paid1
    · exact certified (b := band1) (by decide +kernel) G32.correct (by decide) Panel32.paid1
    · exact certified (b := band1) (by decide +kernel) G64.correct (by decide) Panel64.paid1
  · cases u
    · exact certified (b := band2) (by decide +kernel) G16.correct (by decide) Panel16.paid2
    · exact certified (b := band2) (by decide +kernel) G32.correct (by decide) Panel32.paid2
    · exact certified (b := band2) (by decide +kernel) G64.correct (by decide) Panel64.paid2
  · cases u
    · exact certified (b := band3) (by decide +kernel) G16.correct (by decide) Panel16.paid3
    · exact certified (b := band3) (by decide +kernel) G32.correct (by decide) Panel32.paid3
    · exact certified (b := band3) (by decide +kernel) G64.correct (by decide) Panel64.paid3
  · exact AggregateTerminal.sound in4 u
  · exact AggregateTerminal.sound in5 u
  · exact AggregateTerminal.sound in6 u

end TightPanel

namespace TightGuard

noncomputable def priceAt (b : Band) (v : Point) (u : Owner) : Field :=
  weightField (v.a u) (v.c u) (TightPanel.price b u (v.x b))

noncomputable def numbers (b : Band) (v : Point) (u : Owner) (t : Tag) (m : Nat) :=
  bindN (t.headD 0) fun e => bindN (tagHot t) fun h =>
    (TightPanel.family b u e h m).map (fun p => eval p v.tick)

noncomputable def opening (b : Band) (v : Point) (u : Owner) (t : Tag) (m n : Nat) : Vector :=
  quoteVector u (v.aN u) (v.cN u) m n (numbers b v u t m)

noncomputable def initial (b : Band) (v : Point) (u : Owner) := buildCells (opening b v u)

theorem opening_ok (b : Band) (v : Point) (u : Owner) (t : Tag) (n : Nat) :
    Agree ((priceAt b v u false t n).scale (AggregateOverflow.scale n : Rat))
      (opening b v u t (min 7 n) n) := by
  let p := TightPanel.family b u (t.headD 0) (tagHot t) (min 7 n)
  unfold opening numbers
  rw [bindN_eq, bindN_eq]
  exact quote_price (u := u) (p := p.map (fun x => eval x v.tick))
    (r := p.map (fun x => AggregateCurve.along x b (v.x b))) (v.a_ok u) (v.c_ok u) n
    (along_ok p.miss b v.tick) (along_ok p.hit b v.tick) (along_ok p.extra b v.tick)

theorem debt_blank (b : Band) (v : Point) (u : Owner) (t : Tag) (i : Nat) :
    priceAt b v u true t i = Price.blank := by
  funext k
  cases k <;> exact Rat.mul_zero _

theorem initial_ok (b : Band) (v : Point) (u : Owner) : State (priceAt b v u) (initial b v u) :=
  build_state (opening b v u) (opening_ok b v u) (debt_blank b v u)
    fun t m i j => quote_resume u (v.aN u) (v.cN u) m i j (numbers b v u t m)

noncomputable def input (b : Band) (F : Nat → Book) : Inputs :=
  ⟨TightPanel.price b, fun j => rates (F j) (basis (kind 32 j)).late b,
    fun j => along (F j).prior b⟩

noncomputable def entries (F : AggregateAssembly.Family) (b : Band) := input b (table F b)

theorem sound {F : AggregateAssembly.Family} (hf : Fits F)
    (hl : AggregateLate.Valid AggregateLate.shared)
    (d : AggregateRing.Plan) (hd : d ∈ scheme) : Valid d.band rootFee (entries F d.band) := by
  have good (j : Nat) (hj : j ∈ dates) :
      Proper ((entries F d.band).tariff j) ∧
      (∀ u : Owner, Sufficient d.band (kind (width u) j) j ((entries F d.band).tariff j)) ∧
      AggregateModel.DebtFits d.band j ((entries F d.band).prior j) := by
    delta entries input table
    dsimp only
    rcases dates_split hj with ⟨hm, hj, he⟩ | ⟨hm, hj, he⟩
    · rw [if_neg hj, he]
      exact hf d hd j hm
    · rw [if_pos hj, he]
      exact AggregateFinalWindow.finished hl hd hm
  exact ⟨TightPanel.sound hd, fun j hj => (good j hj).1,
    fun u j hj => (good j hj).2.1 u, fun j hj => (good j hj).2.2⟩

noncomputable def first (q : Task) : Field :=
  AggregateRing.plus (q.op .shortStart 0 (priceAt q.b q.v .u16))
    (q.op .middle 0 (AggregateRing.plus (priceAt q.b q.v .u32) (priceAt q.b q.v .u64)))

noncomputable def field (q : Task) (n : Nat) := q.sweep (days n) (first q)
noncomputable def left (q : Task) := reuse (initial q.b q.v .u16)
noncomputable def right (q : Task) := reuse (together (initial q.b q.v .u32) (initial q.b q.v .u64))
noncomputable def Ready (q : Task) (n : Nat) (Y : Cells) := State (field q n) Y
noncomputable def value (q : Task) := (q.sweep common (first q) false [0,0,0,0] 0).start

theorem identify (q : Task) (E : Band → Inputs) (he : E q.b = input q.b q.F) :
    value q = Task.due q.b q.v (model E) := by
  unfold value first priceAt
  rw [q.op_plus, q.op_weight, q.op_weight, q.op_weight,
    q.sweep_plus, q.sweep_plus, q.sweep_weight, q.sweep_weight, q.sweep_weight]
  unfold Task.due AggregateGuard.charge model
  rw [he]
  have h (a b c : Price) :
      (a.plus (b.plus c)).start = a.start + (b.start + c.start) := by
    simp only [plus_at, Price.start]
    ac_rfl
  unfold AggregateRing.plus
  rw [h]
  rfl

theorem begin {q : Task} {A B : Cells} (h : q.Valid)
    (ha : q.short.checked (left q) A) (hb : q.medium.checked (right q) B) :
    Ready q 0 (together A B) :=
  ((initial_ok q.b q.v .u16).reuse.advance h.size (h.matrix _) ha).add
    (((initial_ok q.b q.v .u32).add (initial_ok q.b q.v .u64)).reuse.advance
      h.size (h.matrix _) hb)

theorem advance {q : Task} {Y Z : Cells} (h : q.Valid) (n : Nat)
    (hy : Ready q n Y) (hz : (q.later ((n + 1) * 3)).checked Y Z) : Ready q (n + 1) Z :=
  State.advance hy h.size (h.matrix _) hz

theorem close {q : Task} {Y : Cells} {u : Nat} (h : q.Valid)
    (hy : Ready q 11 Y) (hu : q.last.bill Y u) : Pays (value q) u :=
  State.bill hy q.last h.size (h.matrix _) hu

theorem receipt {q : Task} {Y : Cells} {u : Nat} (h : q.Valid)
    (hy : Ready q 11 Y) (hu : q.last.bill Y u)
    (E : Band → Inputs) (he : E q.b = input q.b q.F) :
    Pays (Task.due q.b q.v (rated (model E)))
      (AggregateCoins.ceil (Nat.mul (bandNumerator q.b) u) 1000) := by
  have move (a : Owner) :
      AggregateGuard.charge q.v q.b (rated (model E)) a = multiplier q.b * AggregateGuard.charge q.v q.b (model E) a := by
    simp only [AggregateGuard.charge, Price.start, weighted, rated, Price.scale]
    grind
  have hd : Task.due q.b q.v (rated (model E)) =
      multiplier q.b * Task.due q.b q.v (model E) := by
    simp only [Task.due, move, Rat.mul_add]
  rw [hd, ← identify q E he]
  exact (close h hy hu).weight (by decide : 0 < 1000) (bandNumerator q.b)

theorem chargeTight (F : AggregateAssembly.Family) {d : AggregateRing.Plan} (hd : d ∈ scheme)
    (v : Point) (p : AggregateGuard.Plan) (Y : Cells) (u : Nat)
    (h : Ready (task F d.band v p) 11 Y) (hu : (finish d.band v).bill Y u) :
    Pays (Task.due d.band v (rated (model (entries F))))
      (AggregateCoins.ceil (Nat.mul (bandNumerator d.band) u) 1000) :=
  receipt (AggregateAssembly.valid F hd v p) h hu (entries F) rfl

end TightGuard
end TightAggregate
end
