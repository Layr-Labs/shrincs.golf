import ShrincsGolfCandidate.Match.RedPkELaw
import ShrincsGolfCandidate.Match.J8GuessR1

/-! Conditional law of a hidden round-14 guard. We vary the first 125
accepted differences in the actual 63 draws. Rejected halves, their locations
and any high difference are unchanged. -/

namespace ShrincsGolfCandidate.S2769.Red.PkE
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2795.Red (Gen.prob_unif Gen.exists_frame)
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel (fr)
open scoped ENNReal

namespace D

local instance : Fact P_D.Prime := ⟨Match2769.prime_PD⟩

abbrev Draw := Fin D_CALLS → BitVec 256

def split (a : BitVec 256) : List Nat :=
  [(a.extractLsb' 0 128).toNat, (a.extractLsb' 128 128).toNat]

def raw (a : Draw) := (List.ofFn a).flatMap split

theorem raw_lt (a : Draw) : ∀ i ∈ raw a, i < 2^128 := by
  intro i h
  obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp h
  simp only [split,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl <;> exact BitVec.isLt _

private theorem split_inj : Function.Injective split := by
  intro x y he
  simp only [split,List.cons.injEq,BitVec.toNat_inj,and_true] at he
  calc x = x.extractLsb' 128 128 ++ x.extractLsb' 0 128 :=
        (BitVec.extractLsb'_append_extractLsb' (w := 128) (len := 128) (x := x)).symm
    _ = y := by rw [he.1,he.2,BitVec.extractLsb'_append_extractLsb']

private theorem flat_inj (xs ys : List (BitVec 256))
    (h : xs.flatMap split = ys.flatMap split) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [split]
  | cons x xs ih =>
    cases ys with
    | nil => simp [split] at h
    | cons y ys =>
      rw [List.flatMap_cons, List.flatMap_cons] at h
      have hh := List.append_inj h (by simp only [split,List.length_cons])
      rw [split_inj hh.1, ih _ hh.2]

theorem raw_inj : Function.Injective raw :=
  fun _ _ h => List.ofFn_injective (flat_inj _ _ h)

private theorem pack : ∀ (xs : List (BitVec 256)) (ds : List Nat),
    ds.length = (xs.flatMap split).length → (∀ d ∈ ds, d < 2^128) →
    ∃ ys : List (BitVec 256), ys.length = xs.length ∧ ys.flatMap split = ds
  | [], ds, h, _ => by simp at h; exact ⟨[],rfl,h.symm⟩
  | x :: xs, [], h, _ => by simp [split] at h
  | x :: xs, [_], h, _ => by simp [split] at h
  | x :: xs, l :: r :: ds, h, hd => by
    have hl := hd l (by simp)
    have hr := hd r (by simp)
    obtain ⟨ys,hy,e⟩ := pack xs ds (by
      rw [List.flatMap_cons, List.length_append, show (split x).length = 2 from rfl,
        List.length_cons,List.length_cons] at h
      omega) (fun d h => hd d (by simp [h]))
    refine ⟨(BitVec.ofNat 128 r ++ BitVec.ofNat 128 l) :: ys, by simp [hy], ?_⟩
    rw [List.flatMap_cons, e, split, BitVec.extractLsb'_append_eq_left,
      BitVec.extractLsb'_append_eq_right, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hr]
    rfl

theorem pack_raw (a : Draw) (ds : List Nat) (hl : ds.length = (raw a).length)
    (hd : ∀ d ∈ ds, d < 2^128) : ∃ b, raw b = ds := by
  obtain ⟨ys,hy,e⟩ := pack (List.ofFn a) ds hl hd
  rw [List.length_ofFn] at hy
  exact ⟨fun i => ys.get (i.cast hy.symm),by rw [raw, ← List.ofFn_congr hy ys.get,
    List.ofFn_get, e]⟩

def good (ds : List Nat) := ds.filter (· < P_D)
def mark (d : Nat) := if d < P_D then none else some d

private theorem recover (a b : List Nat) (hm : a.map mark = b.map mark)
    (hg : good a = good b) : a = b := by
  induction a generalizing b with
  | nil => simpa using hm
  | cons d a ih =>
    cases b with
    | nil => simp at hm
    | cons e b =>
      simp only [List.map_cons,List.cons.injEq,mark] at hm
      by_cases hd : d < P_D <;> by_cases he : e < P_D <;>
        simp [hd,he] at hm
      · simp [good,hd,he] at hg
        rw [hg.1,ih _ hm hg.2]
      · simp [good,hd,he] at hg
        rw [hm.1, ih _ hm.2 hg]

private theorem replace_good (a b : List Nat) (ha : ∀ d ∈ a, d < 2^128)
    (hb : ∀ d ∈ b, d < P_D) (hl : b.length = (good a).length) :
    ∃ ds, ds.map mark = a.map mark ∧ good ds = b ∧ ∀ d ∈ ds, d < 2^128 := by
  induction a generalizing b with
  | nil =>
    simp [good] at hl
    exact ⟨[],rfl,hl.symm,by simp⟩
  | cons d a ih =>
    rw [List.forall_mem_cons] at ha
    by_cases hd : d < P_D
    · cases b with
      | nil => simp [good,hd] at hl
      | cons e b =>
        rw [List.forall_mem_cons] at hb
        obtain ⟨ds,hm,hg,ht⟩ := ih b ha.2 hb.2 (by simpa [good,hd] using hl)
        refine ⟨e :: ds, ?_, ?_, List.forall_mem_cons.mpr ⟨hb.1.trans (by decide),ht⟩⟩
        · rw [List.map_cons, List.map_cons, hm]; simp [mark,hb.1,hd]
        · simpa [good,hb.1] using hg
    · obtain ⟨ds,hm,hg,ht⟩ := ih b ha.2 hb (by simpa [good,hd] using hl)
      exact ⟨d :: ds, by simp [hm], by simpa [good,hd] using hg,
        List.forall_mem_cons.mpr ⟨ha.1,ht⟩⟩

def kept (a : Draw) := good (raw a)
def residue (n : Nat) (a : Draw) := ((raw a).map mark, (kept a).drop n)

theorem refill (n : Nat) (a : Draw) (ha : n ≤ (kept a).length) (u : Fin n → ZMod P_D) :
    ∃ b, residue n b = residue n a ∧
      kept b = List.ofFn (fun j => (u j).val) ++ (kept a).drop n := by
  let l := List.ofFn (fun j => (u j).val) ++ (kept a).drop n
  have hb : ∀ d ∈ l, d < P_D := by
    intro d hd
    rcases List.mem_append.mp hd with h|h
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
      exact ZMod.val_lt _
    · exact of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_drop h)).2
  have hl : l.length = (kept a).length := by simp [l]; omega
  obtain ⟨ds,hm,hg,ht⟩ := replace_good (raw a) l (raw_lt a) hb hl
  obtain ⟨b,he⟩ := pack_raw a ds (by simpa using congrArg List.length hm) ht
  have e : kept b = l := by rw [kept, he, hg]
  exact ⟨b,Prod.ext (by rw [residue,residue,he]; exact hm)
    (by change (kept b).drop n = _; rw [e]; simp [l,residue]),e⟩


variable {n : Nat}

def atPoint (a : Draw) (i : Fin 2048) :=
  Newton.series i.val 0 (seedDiffs (List.ofFn a))

def values (x : Fin n → Fin 2048) (a : Draw) := fun i => atPoint a (x i)

private def high (n : Nat) (a : Draw) :=
  (kept a).drop n ++ List.replicate (2 * D_CALLS - (kept a).length) 0

private def linear (x : Fin n → Fin 2048) (a : Draw) (u : Fin n → ZMod P_D) :=
  fun i => (∑ j : Fin n, ((x i).val.choose j.val : ZMod P_D) * u j) +
    Newton.series (x i).val n (high n a)

private theorem values_eq (x : Fin n → Fin 2048) (a b : Draw) (ha : n ≤ (kept a).length)
    (u : Fin n → ZMod P_D)
    (h : kept b = List.ofFn (fun j => (u j).val) ++ (kept a).drop n) :
    values x b = linear x a u := by
  have he : (kept b).length = (kept a).length := by
    rw [h, List.length_append, List.length_ofFn, List.length_drop]; omega
  have hs : seedDiffs (List.ofFn b) = List.ofFn (fun j => (u j).val) ++ high n a := by
    change kept b ++ List.replicate (2 * D_CALLS - (kept b).length) 0 = _
    rw [he, h, List.append_assoc]; rfl
  funext i
  simp only [values,atPoint,hs,Newton.series_append,List.length_ofFn,Nat.zero_add,
    Newton.series_ofFn,ZMod.natCast_zmod_val,linear]

private theorem prefix_exists (a : Draw) (ha : n ≤ (kept a).length) :
    ∃ u : Fin n → ZMod P_D, (kept a).take n = List.ofFn fun j => (u j).val := by
  let l := (kept a).take n
  have el : l.length = n := by simp [l,ha]
  refine ⟨fun i => (l.get (i.cast el.symm) : ZMod P_D), ?_⟩
  have ok : ∀ i : Fin l.length, l.get i < P_D := fun i =>
    of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take (l.get_mem i))).2
  simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (ok _)]
  rw [← List.ofFn_congr el l.get,List.ofFn_get]

theorem determine (x : Fin n → Fin 2048) (hx : Function.Injective x) (a b : Draw)
    (ha : n ≤ (kept a).length) (hb : n ≤ (kept b).length)
    (hr : residue n a = residue n b) (he : values x a = values x b) : a = b := by
  obtain ⟨u,hu⟩ := prefix_exists a ha
  obtain ⟨v,hv⟩ := prefix_exists b hb
  have eh : (kept a).drop n = (kept b).drop n := congrArg Prod.snd hr
  have eu := values_eq x a a ha u (by rw [← hu, List.take_append_drop])
  have ev := values_eq x a b ha v (by rw [← hv, eh, List.take_append_drop])
  have inj : Function.Injective (linear x a) :=
    (Newton.low_bijective x hx (fun i => Newton.series (x i).val n (high n a))).1
  have eq := inj (eu.symm.trans (he.trans ev))
  refine raw_inj (recover _ _ (congrArg Prod.fst hr) ?_)
  change kept a = kept b
  conv => lhs; rw [← List.take_append_drop n (kept a)]
  rw [hu,eq,← hv,eh,List.take_append_drop]

theorem realize (x : Fin n → Fin 2048) (hx : Function.Injective x) (a : Draw)
    (ha : n ≤ (kept a).length) (v : Fin n → ZMod P_D) :
    ∃ b, residue n b = residue n a ∧ values x b = v := by
  have sur : Function.Surjective (linear x a) :=
    (Newton.low_bijective x hx (fun i => Newton.series (x i).val n (high n a))).2
  obtain ⟨u,rfl⟩ := sur v
  obtain ⟨b,hr,he⟩ := refill n a ha u
  exact ⟨b,hr,values_eq x a b ha u he⟩

def point (g : GuardSeed) : Fin 2048 := ⟨g.idx,g.idx_lt⟩
def asNode (z : ZMod P_D) : Node := S2795.seedNode (BitVec.ofNat 128 z.val)

theorem asNode_inj : Function.Injective asNode := by
  intro u v e
  have small (z : ZMod P_D) : z.val < 2 ^ 128 :=
    (ZMod.val_lt z).trans (by decide)
  have read (z : ZMod P_D) : (asNode z).toNat = z.val := by
    simp only [asNode,S2795.seedNode,BitVec.toNat_setWidth,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (small z),
      Nat.mod_eq_of_lt ((small z).trans (by decide : 2^128 < 2^129))]
  exact ZMod.val_injective P_D (by rw [← read, e, read])

theorem label_eq (g : GuardSeed) (w : Plant) :
    labelNode w.vals (.inl (.inl g)) = asNode (atPoint (w.draws g.pos) (point g)) := by
  change S2795.seedNode (guardStart w.draws g) = _
  rw [guardStart_eq]; rfl

variable {sd : List GoodDigest} {sw : Words} {w0 : Plant}

private theorem points_frame (g : GuardSeed) (h : ¬ Disclosed sd sw (.inl (.inl g)))
    (hk : (guardPoints sd g.pos).card < n) (hn : n ≤ 2048) :
    ∃ x : Fin n → Fin 2048, Function.Injective x ∧ ∃ i, x i = point g ∧
      ∀ d : GuardSeed, d.pos = g.pos → Disclosed sd sw (.inl (.inl d)) →
        ∃ j, j ≠ i ∧ x j = point d := by
  let K := Finset.univ.filter fun i : Fin 2048 => i.val ∈ guardPoints sd g.pos
  have hK : K.card ≤ (guardPoints sd g.pos).card :=
    Finset.card_le_card_of_injOn Fin.val (fun _ hu => (Finset.mem_filter.mp hu).2)
      Fin.val_injective.injOn
  have hc : point g ∉ K := fun e => h ((point_iff g).2 (Finset.mem_filter.mp e).2)
  obtain ⟨x,hx,i,hi,hs⟩ := Gen.exists_frame K (point g) hc (hK.trans_lt hk)
    (by simpa using hn)
  refine ⟨x,hx,i,hi,fun d he hd => hs (point d) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩)⟩
  rw [← he]
  exact (point_iff d).1 hd


def setRow (w : Plant) (p : PosN) (a : Draw) : Plant :=
  { w with draws := Function.update w.draws p a }

theorem gs_row (w : Plant) (d : GuardSeed) :
    w.gs d = BitVec.ofNat 128 (atPoint (w.draws d.pos) (point d)).val := guardStart_eq w.draws d

theorem setRow_seen (w : Plant) (p : PosN) (a : Draw)
    (hs : ∀ d : GuardSeed, d.pos = p → Disclosed sd sw (.inl (.inl d)) →
      atPoint a (point d) = atPoint (w.draws p) (point d)) :
    Seen sd sw w (setRow w p a) := by
  refine SameSearch.seen (a := w) (b := setRow w p a) ⟨rfl,fun _ _ => rfl⟩ rfl ?_
    (fun c _ => Eq.refl (startNode w.co c)) (fun _ _ => rfl)
    (fun s _ _ => Eq.refl (siteValue w.av s))
  intro d hd
  rw [gs_row,gs_row]
  refine congrArg (fun z : ZMod P_D => BitVec.ofNat 128 z.val) ?_
  change atPoint (Function.update w.draws p a d.pos) (point d) = _
  by_cases he : d.pos = p
  · rw [he,Function.update_self]; exact hs d he hd
  · rw [Function.update_of_ne he]

private theorem restore (w v : Plant) (p : PosN) (h : setRow w p 0 = setRow v p 0)
    (he : w.draws p = v.draws p) : w = v := by
  have e := congrArg (fun x => setRow x p (w.draws p)) h
  simp only [setRow,Function.update_idem,Function.update_eq_self] at e
  rwa [he, Function.update_eq_self] at e

/-- Inject the event times a fresh field element back into the original
observation class. No conditioning on the acceptance pattern is needed. -/
theorem hidden (g : GuardSeed) (hg : ¬ Disclosed sd sw (.inl (.inl g)))
    (hk : (guardPoints sd g.pos).card < n) (hn : n ≤ 2048) (z : Node) :
    Pr[fun w => n ≤ (kept (w.draws g.pos)).length ∧
      labelNode w.vals (.inl (.inl g)) = z | rem sd sw w0] ≤ fr 1 P_D := by
  classical
  obtain ⟨x,hx,i,hi,hs⟩ := points_frame g hg hk hn
  let p := g.pos
  let S := Seen sd sw w0
  let E := fun w : Plant => n ≤ (kept (w.draws p)).length ∧
    labelNode w.vals (.inl (.inl g)) = z
  let A := {w : Plant // S w ∧ E w}
  let B := {w : Plant // S w}
  have changeAt (w : A) (u : ZMod P_D) :
      ∃ v : B, setRow v.val p 0 = setRow w.val p 0 ∧
        residue n (v.val.draws p) = residue n (w.val.draws p) ∧
        values x (v.val.draws p) = Function.update (values x (w.val.draws p)) i u := by
    obtain ⟨b,hr,he⟩ := realize x hx (w.val.draws p) w.property.2.1
      (Function.update (values x (w.val.draws p)) i u)
    have hseen : Seen sd sw w.val (setRow w.val p b) := by
      refine setRow_seen _ _ _ fun d hd h => ?_
      obtain ⟨j,hj,hxj⟩ := hs d hd h
      rw [← hxj]
      exact (congrFun he j).trans (Function.update_of_ne hj _ _)
    refine ⟨⟨_,w.property.1.trans hseen⟩, ?_⟩
    simp only [setRow,Function.update_self,Function.update_idem,hr,he,and_self]
  choose put hput using changeAt
  have inj : Function.Injective (fun y : A × ZMod P_D => put y.1 y.2) := by
    rintro ⟨w,u⟩ ⟨v,t⟩ eq
    obtain ⟨ew,rw',hw⟩ := hput w u
    obtain ⟨ev,rv,hv⟩ := hput v t
    change put w u = put v t at eq
    rw [eq] at ew rw' hw
    have e := hw.symm.trans hv
    have hval (a : A) : asNode (values x (a.val.draws p) i) = z := by
      rw [values,hi,← label_eq]; exact a.property.2.2
    have same : values x (w.val.draws p) = values x (v.val.draws p) := by
      funext j
      by_cases hj : j = i
      · subst j; exact asNode_inj ((hval w).trans (hval v).symm)
      · simpa only [Function.update_of_ne hj] using congrFun e j
    refine Prod.ext (Subtype.ext (restore _ _ p (ew.symm.trans ev) ?_)) ?_
    · exact determine x hx _ _ w.property.2.1 v.property.2.1 (rw'.symm.trans rv) same
    · simpa only [Function.update_self] using congrFun e i
  have hcard := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := ZMod P_D), ZMod.card] at hcard
  have : Nonempty B := ⟨⟨w0,Seen.refl _⟩⟩
  rw [rem, Gen.prob_unif]
  exact Bgs4.Security.WaveD.Kernel.fr_le_fr (b := Nat.card B) (a := Nat.card A)
    Nat.card_pos.ne' Match2769.prime_PD.ne_zero (by rw [one_mul]; exact hcard)

end D

theorem guard_hidden {sd : List GoodDigest} {sw : Words} {w0 : Plant}
    {g : GuardSeed} (hg : ¬ Disclosed sd sw (.inl (.inl g))) (z : Node) :
    Pr[fun w => 125 ≤ (J8.goodHalves w g.pos).length ∧
      (guardPoints sd g.pos).card < 125 ∧ labelNode w.vals (.inl (.inl g)) = z
      | rem sd sw w0] ≤ fr 1 P_D := by
  by_cases hk : (guardPoints sd g.pos).card < 125
  · exact (probEvent_mono fun _ _ h => ⟨h.1,h.2.2⟩).trans
      (D.hidden g hg hk (by decide) z)
  · rw [probEvent_eq_zero_iff.mpr fun _ _ h => hk h.2.1]
    exact bot_le

end ShrincsGolfCandidate.S2769.Red.PkE
