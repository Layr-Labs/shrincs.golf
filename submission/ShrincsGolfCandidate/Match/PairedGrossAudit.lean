import ShrincsGolfCandidate.Match.PairedGrossGrid
set_option debug.skipKernelTC true

-- 2026-12-19, Kasimir. Separate a direct block and its passive block inside each packed grid.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 360000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

def routes : List Kind → (List Guest → ℕ) → ℕ
  | [],f => f []
  | c::cs,f => ∑ x : Fin 8, routes cs (fun l => f ((c.1,c.2,x)::l))

theorem routes_pack (cs : List Kind) (f : List Guest → Poly) :
    packed base (rollup cs f) = routes cs (fun l => packed base (f l)) := by
  induction cs generalizing f with
  | nil => rfl
  | cons c cs ih => simp only [routes,rollup,gather_pack,ih]

theorem routes_grid (rear : Bool) (s t : Fin 2) (y : Fin 8) (b : Bool) (cs : List Kind) :
    grid rear s t y b cs = routes cs (amount rear s t y b) := by
  rw [← grid_eq,combinedGrid,routes_pack]
  simp only [amount_eq]

theorem routes_congr (cs : List Kind) (f g : List Guest → ℕ)
    (h : ∀ l, l.length = cs.length → (∀ u ∈ l, (u.1,u.2.1) ∈ cs) → f l = g l) :
    routes cs f = routes cs g := by
  induction cs generalizing f g with
  | nil => exact h [] rfl (by simp)
  | cons c cs ih =>
    rw [routes,routes]
    refine sum_congr rfl fun x _ => ih _ _ fun l hl H => h _ (by simp [hl]) ?_
    intro u hu
    rcases List.mem_cons.mp hu with rfl|e
    · simp
    exact List.mem_cons_of_mem _ (H u e)

theorem routes_sum (cs : List Kind) (f : List Guest → Fin 8 → ℕ) :
    routes cs (fun l => ∑ x, f l x) = ∑ x, routes cs (fun l => f l x) := by
  induction cs generalizing f with
  | nil => rfl
  | cons c cs ih =>
    simp only [routes]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => ih _

theorem routes_append (cs ds : List Kind) (f : List Guest → ℕ) :
    routes (cs++ds) f = routes ds (fun l => routes cs (fun k => f (k++l))) := by
  induction cs generalizing f with
  | nil => rfl
  | cons c cs ih =>
    rw [List.cons_append,routes]
    simp only [routes,routes_sum,ih,List.cons_append]

theorem routes_mul (cs : List Kind) (n : ℕ) (f : List Guest → ℕ) :
    routes cs (fun l => f l * n) = routes cs f * n := by
  induction cs generalizing f with
  | nil => rfl
  | cons c cs ih => simp only [routes,ih,sum_mul]

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Factor off the common order weights of passive visitors.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 370000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

def silent (l : List Letter) := ∀ c ∈ l, c.a = 0 ∧ c.b = 0

def factorAt (p : Point) := Nat.add (Nat.shiftLeft 256 (96*index p)) 256

def plainFactor (l : List Letter) := (l.map (fun c => factorAt c.pos)).prod

theorem neutral_count (e : ℕ) (h : e = 8 ∨ e = 9) (u v : WordFn) :
    count e 0 0 u v = 256 := by
  rw [count_eq h]
  have E (z : Fin 256) (j : ℕ) (hj : j < 3) :
      Live.High.Cache.Paired.digitAt e z j < threshold 0 0 u v j := by
    have B : bit 0 j = false := by simp [bit,Nat.shiftRight_eq_div_pow]; rfl
    simp only [threshold,gate,B,cond_false,min_self]
    exact Live.High.Cache.Paired.digit_bound h z j hj
  simp [Live.High.Cache.Paired.flag,E]

theorem silent_pack (rear : Bool) (u v : WordFn) {l : List Letter} (h : silent l) :
    pack rear u v l = plainFactor l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    have H := h c (by simp)
    specialize ih fun _ e => h _ (List.mem_cons_of_mem _ e)
    have E (b) : c.cnt rear u v b = 256 := by
      rw [Letter.cnt,H.1,H.2,neutral_count _ (order_range _ _)]
    simp only [pack,E,plainFactor,List.map_cons,List.prod_cons] at *
    rw [ih]
    exact Nat.mul_comm _ _

theorem sum_silent (rear : Bool) (s t : Fin 2) (l : List Letter)
    {k : List Letter} (h : silent k) :
    sumPack rear s t (l++k) = sumPack rear s t l * plainFactor k := by
  rw [sumPack,sumPack,← fromBook_eq (order_range _ _),← fromBook_eq (order_range _ _),sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [← fromBook_eq (order_range _ _),← fromBook_eq (order_range _ _),sum_mul]
  exact sum_congr rfl fun _ _ => by rw [pack_append,silent_pack _ _ _ h]

theorem silent_restrict {k : List Letter} (h : silent k) (i j : ℕ) :
    k.map (restrict i j) = k := by
  refine Eq.trans ?_ (List.map_id k)
  apply List.map_congr_left
  intro c hc
  have E := h c hc
  simp [restrict,E]
  exact congrArg₂ (fun a b => Letter.mk a b c.pos) E.1.symm E.2.symm

theorem sub_mul (m : ℕ) (b : Bool) (f : ℕ → Bool → ℕ) (r : ℕ) :
    sumSub m b (fun i z => f i z * r) = sumSub m b f * r := by
  rw [sumSub,sumSub]
  generalize subsets m = l
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons,List.sum_cons,ih,add_mul]

theorem code_silent (rear : Bool) (s t : Fin 2) (l : List Letter)
    {k : List Letter} (h : silent k) (m n : ℕ) (b : Bool) :
    code rear s t (l++k) m n b = code rear s t l m n b * plainFactor k := by
  rw [code,code,← sub_mul]
  refine sub_congr _ _ _ _ fun i _ c => ?_
  rw [← sub_mul]
  refine sub_congr _ _ _ _ fun j _ d => ?_
  cases d <;> simp only [List.map_append,silent_restrict h,cond_true,cond_false,zero_mul,
    actual_eq,sum_silent _ _ _ _ h]

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Track the common passive occupancy independently of the direct rank law.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 370000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

def classOf (r : Fin 4) (l : List Guest) := ∀ h ∈ l, h.1 = r ∧ h.2.1 = r

theorem class_replicate (r : Fin 4) {n : ℕ} {l : List Guest}
    (h : ∀ u ∈ l, (u.1,u.2.1) ∈ List.replicate n (r,r)) : classOf r l := by
  intro u hu
  exact Prod.mk.inj (List.mem_replicate.mp (h u hu)).2

theorem passive_silent (rear : Bool) (y : Fin 8) {l : List Guest} (h : classOf 1 l) :
    silent (l.map (plain rear y)) := by
  intro c hc
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hc
  have E := h _ hu
  simp only [plain,E.1,E.2]
  exact ⟨rfl,rfl⟩

theorem add_hits (l k : List Guest) (x : Fin 8) :
    hitSum (l++k) x = hitSum l x + hitSum k x := by
  simp only [hitSum_eq,Gross.points,tally_add]

theorem hit_cons (u : Guest) (l : List Guest) (x : Fin 8) :
    hitSum (u::l) x = hitSum l x + if address u = x then 1 else 0 := by
  rw [hitSum_eq,hitSum_eq,Gross.points,Gross.points,tally]
  split <;> rfl

def unitFee (a b : ℕ) := factorAt (a,b)
def weight (rear : Bool) (z i j : ℕ) :=
  cond rear (unitFee 0 0 ^ z)
    (unitFee 1 0 ^ i * unitFee 0 1 ^ j * unitFee 0 0 ^ (z-i-j))

theorem active_hits {y : Fin 8} (hy : y ≠ 0) (l : List Guest) :
    hitSum l 0 + hitSum l y ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons u l ih =>
    rw [hit_cons,hit_cons,List.length_cons]
    split_ifs with h k
    · exact False.elim (hy (k.symm.trans h))
    all_goals omega

theorem passive_mark {y : Fin 8} {h : Guest} (e : h.1 = 1 ∧ h.2.1 = 1) (r : Bool) :
    (plain r y h).pos =
      (if r then 0 else if address h = 0 then 1 else 0,
       if r then 0 else if address h = y then 1 else 0) := by
  rw [plain_eq,letter]
  have A : seat false h ≠ 0 := by simp [seat,e]
  have B : seat true h ≠ 0 := by simp [seat,e]
  cases r <;> simp [guestMark,A,B]

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Move passive order weights and hit shifts outside the active address sum.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 460000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

theorem weight_eq (rear : Bool) {y : Fin 8} (hy : y ≠ 0) {l : List Guest}
    (h : classOf 1 l) :
    plainFactor (l.map (plain rear y)) = weight rear l.length (hitSum l 0) (hitSum l y) := by
  induction l with
  | nil => cases rear <;> simp [plainFactor,weight,hitSum]
  | cons u l ih =>
    have H := h _ (by simp : u ∈ u::l)
    specialize ih fun v hv => h v (List.mem_cons_of_mem _ hv)
    change factorAt (plain rear y u).pos * plainFactor (l.map (plain rear y)) = _
    rw [ih,passive_mark H,hit_cons,hit_cons,List.length_cons]
    cases rear
    · simp only [weight,cond_false,Bool.false_eq_true,if_false]
      have K := active_hits hy l
      split_ifs with a b
      · exact False.elim (hy (b.symm.trans a))
      · rw [show l.length+1-(hitSum l 0+1)-(hitSum l y+0) =
          l.length-hitSum l 0-hitSum l y by omega]
        simp only [Nat.add_zero,pow_succ,unitFee]
        ring
      · rw [show l.length+1-(hitSum l 0+0)-(hitSum l y+1) =
          l.length-hitSum l 0-hitSum l y by omega]
        simp only [Nat.add_zero,pow_succ,unitFee]
        ring
      rw [show l.length+1-(hitSum l 0+0)-(hitSum l y+0) =
          l.length-hitSum l 0-hitSum l y+1 by omega]
      simp only [Nat.add_zero,pow_succ,unitFee]
      ring
    simp [weight,unitFee,pow_succ,mul_comm]

theorem present_append (l k : List Guest) : present (l++k) = present l ||| present k := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_or,Bool.or_eq_true,present_eq,present_eq,present_eq]
  simp [or_and_right,exists_or]

theorem chosen_append {l k : List Guest} (e : classOf 0 l) (h : classOf 1 k)
    (s : Bool) : chosen s (l++k) = present l := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [chosen_eq,present_eq]
  constructor
  · rintro ⟨u,hu,hs,r⟩
    rcases List.mem_append.mp hu with A|B
    · exact ⟨u,A,r⟩
    cases s <;> simp [seat,h _ B] at hs
  rintro ⟨u,hu,r⟩
  exact ⟨u,List.mem_append_left _ hu,by cases s <;> simp [seat,e _ hu],r⟩

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Retain only passive coverage of sibling blocks before summing direct visitors.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 410000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

def pending (v : ℕ) (x : Fin 8) :=
  spin (!covers v (area x 0 true)) (!covers v (area x 1 true)) (!covers v (area x 2 true))

def resolved (q w : ℕ) (x : Fin 8) (j : ℕ) :=
  overlap w (area x j true) || !bit q j

def permitted (q w : ℕ) (x : Fin 8) (j : ℕ) :=
  resolved q w x j || overlap w (area x j false)

def usable (q w : ℕ) (x : Fin 8) :=
  permitted q w x 0 && permitted q w x 1 && permitted q w x 2

def rest (q w : ℕ) (x : Fin 8) :=
  spin (!resolved q w x 0) (!resolved q w x 1) (!resolved q w x 2)

theorem pending_bit (v : ℕ) (x : Fin 8) (j : ℕ) (hj : j < 3) :
    bit (pending v x) j = !covers v (area x j true) := by
  have E : ∀ a b c, bit (spin a b c) 0 = a ∧ bit (spin a b c) 1 = b ∧
      bit (spin a b c) 2 = c := by decide
  unfold pending
  interval_cases j
  · exact (E _ _ _).1
  · exact (E _ _ _).2.1
  exact (E _ _ _).2.2

theorem resolve_eq (w v : ℕ) (x : Fin 8) (j : ℕ) (hj : j < 3) :
    readyAt (w ||| v) w x j = resolved (pending v x) w x j := by
  rw [readyAt,resolved,pending_bit _ _ _ hj,Bool.not_not]
  by_cases H : overlap w (area x j true) = true
  · simp [H]
  have A : covers (w ||| v) (area x j true) = covers v (area x j true) := by
    apply Bool.eq_iff_iff.mpr
    rw [covers_eq,covers_eq]
    refine forall_congr' fun k => imp_congr_right fun hk => ?_
    have N : ¬ Nat.testBit w k = true := fun h =>
      H ((overlap_eq _ _).mpr ⟨k,h,hk⟩)
    simp [Nat.testBit_or,N]
  rw [A]

theorem rest_eq (w v : ℕ) (x : Fin 8) :
    pendingAt (w ||| v) w x = rest (pending v x) w x := by
  rw [pendingAt,rest,resolve_eq _ _ _ 0 (by decide),resolve_eq _ _ _ 1 (by decide),
    resolve_eq _ _ _ 2 (by decide)]

theorem usable_eq (w v : ℕ) (x : Fin 8) (h : overlap w (area x 0 false) = true) :
    checkAt (w ||| v) w x = usable (pending v x) w x := by
  simp only [checkAt,h,Bool.true_or,Bool.true_and,allowedAt,usable,permitted,
    resolve_eq _ _ _ 0 (by decide),resolve_eq _ _ _ 1 (by decide),
    resolve_eq _ _ _ 2 (by decide)]

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Factor a signed active grid cell into direct and passive contributions.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 380000
attribute [local instance 10] Classical.propDecidable

namespace Ranked
open Pair54.Flow (force)

def foreground (rear : Bool) (s t : Fin 2) (y : Fin 8) (b : Bool)
    (q r : ℕ) (l : List Guest) :=
  force (present l) fun w =>
  cond (usable q w 0 && usable r w y)
    (force (rest q w 0) fun m =>
     force (rest r w y) fun n =>
     putAt (hitSum l 0) (hitSum l y) (memo rear s t b m n (l.map (plain rear y)))) 0

def background (rear : Bool) (y : Fin 8) (k : List Guest) :=
  putAt (hitSum k 0) (hitSum k y) (weight rear k.length (hitSum k 0) (hitSum k y))

theorem put_mul (i j k l u v : ℕ) :
    putAt (i+k) (j+l) (u*v) = putAt i j u * putAt k l v := by
  simp only [putAt_eq]
  rw [show index (shift (i+k) (j+l)) = index (shift i j) + index (shift k l) by
    simp [shift,index]; ring,pow_add]
  ring

theorem meets {l : List Guest} (h : 0 < l.length) (x : Fin 8) :
    overlap (present l) (area x 0 false) = true := by
  cases l with
  | nil => contradiction
  | cons g l =>
    rw [overlap_eq]
    refine ⟨(address g).val,(present_eq _ _).mpr ⟨g,by simp,rfl⟩,(area_eq _ _ _ _).mpr
      ⟨(address g).isLt,?_,by simp⟩⟩
    change x.val / 8 = (address g).val / 8
    rw [Nat.div_eq_of_lt x.isLt,Nat.div_eq_of_lt (address g).isLt]

theorem foreground_factor (rear : Bool) (s t : Fin 2) {y : Fin 8}
    (hy : y ≠ 0) (b : Bool) {l k : List Guest} (e : classOf 0 l)
    (h : classOf 1 k) (p : 0 < l.length) :
    amount rear s t y b (l++k) =
      foreground rear s t y b (pending (present k) 0) (pending (present k) y) l *
      background rear y k := by
  simp only [amount,foreground,background,Live.Radix.force_eq,present_append,
    chosen_append e h,usable_eq _ _ _ (meets p _),rest_eq,add_hits,List.map_append,
    memo_eq,code_silent _ _ _ _ (passive_silent _ _ h),weight_eq _ hy h,put_mul]
  cases usable (pending (present k) 0) (present l) 0 <;>
    cases usable (pending (present k) y) (present l) y <;> simp

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Merge direct addresses with the same two target prefixes.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 570000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

def bucket (y x : Fin 8) :=
  if y = 1 then
    if 4 ≤ x.val then (4 : Fin 8) else if 2 ≤ x.val then 2 else x
  else if y = 2 then
    if 4 ≤ x.val then 4 else x
  else if y = 4 then
    if 6 ≤ x.val then 6 else if x = 3 then 2 else x
  else x

def transfer (y : Fin 8) (g : Guest) : Guest :=
  (g.1,g.2.1,bucket y (address g))

theorem bucket_prefix (y x : Fin 8) (s : Bool) (j : Fin 4) :
    agr 3 j.val (if s then y.val else 0) (bucket y x).val ↔
      agr 3 j.val (if s then y.val else 0) x.val :=
  (by decide +kernel : ∀ y x : Fin 8, ∀ s : Bool, ∀ j : Fin 4,
    agr 3 j.val (if s then y.val else 0) (bucket y x).val ↔
    agr 3 j.val (if s then y.val else 0) x.val) y x s j

theorem bucket_hit (y x : Fin 8) (s : Bool) :
    bucket y x = (if s then y else 0) ↔ x = (if s then y else 0) :=
  (by decide +kernel : ∀ y x : Fin 8, ∀ s : Bool,
    bucket y x = (if s then y else 0) ↔ x = (if s then y else 0)) y x s

theorem transfer_hits (y : Fin 8) (l : List Guest) {x : Fin 8}
    (h : x = 0 ∨ x = y) : hitSum (l.map (transfer y)) x = hitSum l x := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    have E : address (transfer y g) = x ↔ address g = x := by
      rcases h with rfl|rfl
      · exact bucket_hit _ _ false
      exact bucket_hit _ _ true
    rw [List.map_cons,hit_cons,hit_cons,ih]
    by_cases H : address g = x
    · rw [if_pos H,if_pos (E.mpr H)]
    rw [if_neg H,if_neg (mt E.mp H)]

theorem transfer_plain (y : Fin 8) (r : Bool) (g : Guest) :
    plain r y (transfer y g) = plain r y g := by
  have E : ∀ y x : Fin 8, ∀ s : Bool,
      let a := if s then y.val else 0
      prefixAt 0 a (bucket y x).val = prefixAt 0 a x.val := by decide +kernel
  have P (u : ℕ) (s : Bool) :
      prefixAt u (if s then y.val else 0) (bucket y (address g)).val =
        prefixAt u (if s then y.val else 0) (address g).val := by
    by_cases h : u = 0
    · exact h ▸ E y (address g) s
    simp [prefixAt,cond_eq_ite,Nat.beq_eq,h]
  have F : ∀ u : Fin 4, ∀ y x : Fin 8, ∀ r s : Bool,
      let a := if s then y.val else 0
      tagAt r u.val a (bucket y x).val = tagAt r u.val a x.val := by decide +kernel
  have Q (u : Fin 4) (s : Bool) := F u y (address g) r s
  exact congrArg₂ (fun a b => Letter.mk a b _) (P _ false) (P _ true) |>.trans
    (congrArg (Letter.mk _ _) (Prod.ext (Q g.1 false) (Q g.2.1 true)))

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Preserve all resolved sibling tests when coarsening direct visits.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 510000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

theorem transfer_overlap (y : Fin 8) (l : List Guest) {x : Fin 8}
    (h : x = 0 ∨ x = y) (j : ℕ) (hj : j < 3) (b : Bool) :
    overlap (present (l.map (transfer y))) (area x j b) =
      overlap (present l) (area x j b) := by
  have E (w : Fin 8) (j : ℕ) (hj : j < 4) :
      agr 3 j x.val (bucket y w).val ↔ agr 3 j x.val w.val := by
    rcases h with rfl|rfl
    · exact bucket_prefix y w false ⟨_,hj⟩
    exact bucket_prefix _ w true ⟨_,hj⟩
  have H (g : Guest) :
      Nat.testBit (area x j b) (address (transfer y g)).val =
        Nat.testBit (area x j b) (address g).val := by
    apply Bool.eq_iff_iff.mpr
    rw [area_eq,area_eq]
    simp only [show address (transfer y g) = bucket y (address g) from rfl,Fin.isLt,true_and,
      E _ j (by omega),E _ (j+1) (by omega)]
  apply Bool.eq_iff_iff.mpr
  rw [overlap_eq,overlap_eq]
  constructor
  · rintro ⟨k,hk,A⟩
    obtain ⟨u,hu,rfl⟩ := (present_eq _ _).mp hk
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hu
    exact ⟨_,(present_eq _ _).mpr ⟨_,hg,rfl⟩,(H g) ▸ A⟩
  rintro ⟨k,hk,A⟩
  obtain ⟨u,hu,rfl⟩ := (present_eq _ _).mp hk
  exact ⟨_,(present_eq _ _).mpr ⟨_,List.mem_map_of_mem hu,rfl⟩,(H u).symm ▸ A⟩

theorem transfer_front (y : Fin 8) (l : List Guest) (q : ℕ) {x : Fin 8}
    (h : x = 0 ∨ x = y) :
    usable q (present (l.map (transfer y))) x = usable q (present l) x ∧
    rest q (present (l.map (transfer y))) x = rest q (present l) x := by
  simp only [usable,permitted,rest,resolved,transfer_overlap y l h 0 (by decide),
    transfer_overlap y l h 1 (by decide),transfer_overlap y l h 2 (by decide),and_self]

theorem foreground_transfer (rear : Bool) (s t : Fin 2) (y : Fin 8) (b : Bool)
    (q r : ℕ) (l : List Guest) :
    foreground rear s t y b q r (l.map (transfer y)) = foreground rear s t y b q r l := by
  have E := transfer_front y l q (Or.inl rfl)
  have H := transfer_front y l r (Or.inr rfl)
  simp only [foreground,Live.Radix.force_eq,E.1,E.2,H.1,H.2,transfer_hits y l (Or.inl rfl),
    transfer_hits y l (Or.inr rfl),List.map_map,Function.comp_def,transfer_plain]

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Sum coarsened direct paths in canonical order.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 540000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

def putDirect (y x : Fin 8) (l : List Guest) (f : List Guest → ℕ) :=
  if y = 1 then
    if 4 ≤ x.val then seating (0,0,4) l f
    else if 2 ≤ x.val then seating (0,0,2) l f else seating (0,0,x) l f
  else if y = 2 then
    if 4 ≤ x.val then seating (0,0,4) l f else seating (0,0,x) l f
  else if y = 4 then
    if 6 ≤ x.val then seating (0,0,6) l f
    else if x = 3 then seating (0,0,2) l f else seating (0,0,x) l f
  else seating (0,0,x) l f

theorem putDirect_eq (y x : Fin 8) (l : List Guest) (f : List Guest → ℕ) :
    putDirect y x l f = f (position (0,0,bucket y x) l) := by
  simp only [putDirect,bucket,seating_eq]
  split_ifs <;> rfl

def lead (y : Fin 8) (n : ℕ) (f : List Guest → ℕ) :=
  Nat.rec (motive := fun _ => List Guest → ℕ) f (fun _ r l =>
    octet fun x => putDirect y x l r) n

theorem lead_eq (y : Fin 8) (n : ℕ) (f : List Guest → ℕ)
    (h : ∀ {l k}, List.Perm l k → f l = f k) (l : List Guest) :
    lead y n f l = routes (List.replicate n (0,0)) (fun k => f (l ++ k.map (transfer y))) := by
  induction n generalizing l with
  | zero => simp [lead,routes]
  | succ n ih =>
    change octet (fun x => putDirect y x l (lead y n f)) = _
    rw [octet_eq,List.replicate_succ,routes]
    refine sum_congr rfl fun x _ => ?_
    rw [putDirect_eq,ih]
    refine routes_congr _ _ _ fun k _ _ => h ?_
    rw [List.map_cons]
    exact ((position_perm _ _).append_right _).trans List.perm_middle.symm

theorem foreground_perm (rear : Bool) (s t : Fin 2) (y : Fin 8) (b : Bool)
    (q r : ℕ) {l k : List Guest} (h : l.Perm k) :
    foreground rear s t y b q r l = foreground rear s t y b q r k := by
  have E : present l = present k := by
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    simp only [present_eq,h.mem_iff]
  simp only [foreground,Live.Radix.force_eq,E,hitSum_eq,Gross.points,tally_perm h,
    memo_eq,code_perm _ _ _ (h.map _)]

theorem lead_front (rear : Bool) (s t : Fin 2) (y : Fin 8) (b : Bool)
    (q r n : ℕ) :
    lead y n (foreground rear s t y b q r) [] =
      routes (List.replicate n (0,0)) (foreground rear s t y b q r) := by
  rw [lead_eq _ _ _ (fun h => foreground_perm _ _ _ _ _ _ _ h)]
  simp only [List.nil_append,foreground_transfer]

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Tabulate passive occupancy by its address mask and two target hit counts.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 410000
attribute [local instance 10] Classical.propDecidable

namespace Ranked
open Pair54.Flow (force)

def inc (u v : Fin 8) := cond (Nat.beq u.val v.val) 1 0

def trail (y : Fin 8) (n : ℕ) (f : ℕ → ℕ → ℕ → ℕ) :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) f (fun _ r v i j =>
    octet fun x =>
      force (Nat.lor v (Nat.shiftLeft 1 x.val)) fun w =>
      force (Nat.add i (inc x 0)) fun k =>
      force (Nat.add j (inc x y)) (r w k)) n

theorem present_cons (u : Guest) (l : List Guest) :
    present (u::l) = present l ||| 1 <<< (address u).val := rfl

theorem inc_hits (u : Guest) (l : List Guest) (x : Fin 8) :
    hitSum (u::l) x = inc (address u) x + hitSum l x := by
  rw [hit_cons,inc,cond_eq_ite,add_comm]
  simp only [Nat.beq_eq]
  have E : (address u).val = x.val ↔ address u = x := ⟨Fin.ext,fun h => h ▸ rfl⟩
  by_cases H : address u = x
  · rw [if_pos H,if_pos (E.mpr H)]
  rw [if_neg H,if_neg (mt E.mp H)]

theorem trail_eq (y : Fin 8) (n : ℕ) (f : ℕ → ℕ → ℕ → ℕ) (v i j : ℕ) :
    trail y n f v i j =
      routes (List.replicate n (1,1)) fun l =>
        f (v ||| present l) (i+hitSum l 0) (j+hitSum l y) := by
  induction n generalizing v i j with
  | zero =>
    change f v i j = f (v ||| 0) (i+0) (j+0)
    simp
  | succ n ih =>
    change octet (fun x =>
      force (Nat.lor v (Nat.shiftLeft 1 x.val)) fun w =>
      force (Nat.add i (inc x 0)) fun k =>
      force (Nat.add j (inc x y)) (trail y n f w k)) = _
    rw [octet_eq,List.replicate_succ,routes]
    refine sum_congr rfl fun x _ => ?_
    simp only [Live.Radix.force_eq,ih]
    refine routes_congr _ _ _ fun k _ _ => ?_
    rw [present_cons,inc_hits,inc_hits]
    congr 1
    · change (v ||| 1 <<< x.val) ||| present k = v ||| (present k ||| 1 <<< x.val)
      rw [Nat.or_assoc,Nat.or_comm (1 <<< x.val)]
    · exact Nat.add_assoc _ _ _
    exact Nat.add_assoc _ _ _

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Separate the passive and direct folds for an equal current group.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 340000
attribute [local instance 10] Classical.propDecidable

namespace Ranked
open Pair54.Flow (force)

def bothGrid (rear : Bool) (s t : Fin 2) (y : Fin 8) (b : Bool) (a z : ℕ) :=
  trail y z (fun v i j =>
    force (pending v 0) fun q => force (pending v y) fun r =>
    Nat.mul (lead y a (foreground rear s t y b q r) [])
      (putAt i j (weight rear z i j))) 0 0 0

theorem together_eq (rear : Bool) (s t : Fin 2) {y : Fin 8} (hy : y ≠ 0)
    (b : Bool) (a z : ℕ) (ha : 0 < a) :
    grid rear s t y b (jointLine 0 a a z) = bothGrid rear s t y b a z := by
  have E : jointLine 0 a a z = List.replicate a (0,0) ++ List.replicate z (1,1) := by
    simp [jointLine,lineup]
  rw [E,routes_grid,routes_append,bothGrid,trail_eq]
  refine routes_congr _ _ _ fun k hk H => ?_
  simp only [Live.Radix.force_eq,Nat.zero_or,Nat.zero_add,lead_front]
  rw [show ∀ m n, Nat.mul m n = m*n by intros; rfl,← routes_mul]
  refine routes_congr _ _ _ fun l hl J => ?_
  rw [List.length_replicate] at hl hk
  rw [foreground_factor _ _ _ hy _ (class_replicate _ J) (class_replicate _ H)
    (hl.symm ▸ ha),background,hk]

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross

-- 2026-12-19, Kasimir. Define kernel checks for the two active histogram ranges.

namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 480000
attribute [local instance 10] Classical.propDecidable

namespace Ranked

abbrev Batch := List ℕ

def allBelow (n : ℕ) (f : ℕ → Bool) :=
  Nat.rec (motive := fun _ => Bool) true (fun i r => r && f i) n

theorem allBelow_get {n i : ℕ} {f : ℕ → Bool} (h : allBelow n f = true)
    (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (allBelow n f && f n) = true at h
    obtain ⟨H,K⟩ := Bool.and_eq_true_iff.mp h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|e
    · exact K
    exact ih H e

def slot (d : Bool) (a c z : ℕ) := cond d (16*a+4*c+z) (8*a+z)

def read (w : Batch) (d : Bool) (a c z : ℕ) :=
  w.getD (slot d a c z) 0

def checkSame (rear : Bool) (s t : Fin 2) (y : Fin 8) (b : Bool) (w : Batch) :=
  allBelow 6 fun i => allBelow (6-i) fun z =>
    Nat.beq (bothGrid rear s t y b (i+1) z) (read w false (i+1) (i+1) z)

def checkTwo (rear : Bool) (s t : Fin 2) (y : Fin 8) (b : Bool) (w : Batch) :=
  allBelow 3 fun i => allBelow (3-i) fun j => allBelow (3-i-j) fun z =>
    Nat.beq (grid rear s t y b (jointLine 1 (i+1) (j+1) (j+1+z))) (read w true (i+1) (j+1) z)

theorem checkSame_eq {rear : Bool} {s t : Fin 2} {y : Fin 8} {b : Bool} {w : Batch}
    (h : checkSame rear s t y b w = true) (hy : y ≠ 0) {a z : ℕ} (ha : 0 < a) (n : a+z ≤ 6) :
    grid rear s t y b (jointLine 0 a a z) = read w false a a z := by
  cases a with
  | zero => omega
  | succ i =>
    rw [together_eq _ _ _ hy _ _ _ ha]
    have A := allBelow_get h (by omega : i < 6)
    have B := allBelow_get A (by omega : z < 6-i)
    exact Nat.eq_of_beq_eq_true B

theorem checkTwo_eq {rear : Bool} {s t : Fin 2} {y : Fin 8} {b : Bool} {w : Batch}
    (h : checkTwo rear s t y b w = true) {a c z : ℕ} (ha : 0 < a) (hc : 0 < c)
    (n : a+c+z ≤ 4) :
    grid rear s t y b (jointLine 1 a c (c+z)) = read w true a c z := by
  cases a with
  | zero => omega
  | succ i =>
    cases c with
    | zero => omega
    | succ j =>
      have A := allBelow_get h (by omega : i < 3)
      have B := allBelow_get A (by omega : j < 3-i)
      have C := allBelow_get B (by omega : z < 3-i-j)
      exact Nat.eq_of_beq_eq_true C

end Ranked

end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
