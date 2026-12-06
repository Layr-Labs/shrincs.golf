import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field
import ShrincsGolfCandidate.Caps2833.Semantics.Address
import Mathlib.Tactic

set_option Elab.async false

section

namespace F5Caps2837.PrivateGroup
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- Low 119-bit lanes and the accepted high plane. The high plane's quotient enumerates each fiber. -/
abbrev Raw (L R g K : Nat) := Fin (L^g) × Fin (K * R^g)
abbrev Targets (L R g : Nat) := Fin g → Fin (R * L)
abbrev high {L R : Nat} (x : Fin (R*L)) : Fin R := (finProdFinEquiv.symm x).1
abbrev low {L R : Nat} (x : Fin (R*L)) : Fin L := (finProdFinEquiv.symm x).2

def decode {L R g K : Nat} (x : Raw L R g K) : Targets L R g := fun j =>
  finProdFinEquiv (finFunctionFinEquiv.symm ((finProdFinEquiv.symm x.2).2) j,
                   finFunctionFinEquiv.symm x.1 j)

def encode {L R g K : Nat} (copy : Fin K) (target : Targets L R g) : Raw L R g K :=
  (finFunctionFinEquiv (fun j => low (target j)),
   finProdFinEquiv (copy, finFunctionFinEquiv (fun j => high (target j))))

theorem decode_encode {L R g K : Nat} (copy : Fin K) (target : Targets L R g) :
    decode (encode copy target) = target := by
  funext j
  simp only [decode,encode,Equiv.symm_apply_apply]
  exact finProdFinEquiv.apply_symm_apply (target j)

theorem encode_decode {L R g K : Nat} (x : Raw L R g K) :
    encode (finProdFinEquiv.symm x.2).1 (decode x) = x := by
  rcases x with ⟨u,v⟩
  obtain ⟨⟨c,y⟩,rfl⟩ := finProdFinEquiv.surjective v
  simp [encode,decode,high,low]

def jointFiber {L R g K : Nat} (target : Targets L R g) :
    { x : Raw L R g K // decode x = target } ≃ Fin K where
  toFun x := (finProdFinEquiv.symm x.val.2).1
  invFun c := ⟨encode c target,decode_encode c target⟩
  left_inv := by
    rintro ⟨x,hx⟩
    subst target
    exact Subtype.ext (encode_decode x)
  right_inv c := by simp [encode]

theorem joint_card {L R g K : Nat} (target : Targets L R g) :
    Fintype.card { x : Raw L R g K // decode x = target } = K := by
  rw [Fintype.card_congr (jointFiber target), Fintype.card_fin]

/-- This exposes the exact little-endian arithmetic of the decoder, without a noncomputable digit ordering. -/
theorem digits {L R g K : Nat} (x : Raw L R g K) (j : Fin g) :
    (decode x j).val = (x.1.val / L^j.val % L) + L*((x.2.val % R^g) / R^j.val % R) := rfl

abbrev span : Nat := 638^512
abbrev copies : Nat := 2^5120 / span
abbrev remainder : Nat := 2^5120 % span

theorem physical_joint_fiber (target : Targets (2^119) 638 512) :
    Fintype.card { x : Raw (2^119) 638 512 copies // decode x = target } = copies := joint_card target

theorem discarded : remainder * 2^325 < 2^5120 := by decide +kernel
theorem partition : copies*span+remainder=2^5120 := by decide +kernel
theorem stream_dimensions : 238*256=119*512 ∧ 20*256=5120 ∧ 238+20=258 := by decide

theorem group_counts :
    (1024*22+512*21+1024*22+4096+2048)/512 = 121 ∧
    (1024*22+512*20+512*21+4096+2048)/512 = 97 := by decide

theorem all_positions_error : (121*2^37)*remainder*2^281 < 2^5120 := by decide +kernel
#print axioms joint_card
#print axioms digits
#print axioms physical_joint_fiber
#print axioms all_positions_error
end F5Caps2837.PrivateGroup
end

section

namespace F5Caps2837.PrivateGroup
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- On rejected high planes the physical implementation emits one fixed vector. -/
def fallbackMass {T : Type} [Fintype T] [DecidableEq T] (zero : T) (δ : ℚ) (t : T) : ℚ :=
  (1-δ)/(Fintype.card T:ℚ) + if t=zero then δ else 0

theorem exact_l1 {T : Type} [Fintype T] [DecidableEq T] (zero : T) (δ : ℚ) (hd : 0 ≤ δ) :
    (∑ t : T, |fallbackMass zero δ t - 1/(Fintype.card T:ℚ)|) =
    2*δ*(1-1/(Fintype.card T:ℚ)) := by
  haveI : Nonempty T := ⟨zero⟩
  let N := (Fintype.card T:ℚ)
  have hN : 1 ≤ N := by
    change (1:ℚ) ≤ (Fintype.card T:ℚ)
    exact_mod_cast (show 1 ≤ Fintype.card T from Fintype.card_pos)
  have hN0 : 0 < N := by linarith
  have hdiv : 0 ≤ δ/N := by positivity
  have hδ : δ/N ≤ δ := div_le_self hd hN
  have he (t : T) : |fallbackMass zero δ t - 1/(Fintype.card T:ℚ)| =
      δ/N + if t = zero then δ - 2*δ/N else 0 := by
    change |(1-δ)/N + (if t=zero then δ else 0)-1/N| = _
    by_cases h : t=zero
    · simp only [h,if_pos]; rw [show (1-δ)/N+δ-1/N=δ-δ/N by ring, abs_of_nonneg (sub_nonneg.mpr hδ)]; ring
    · simp only [if_neg h,add_zero]; rw [show (1-δ)/N-1/N= -(δ/N) by ring, abs_neg, abs_of_nonneg hdiv]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  change N*(δ/N)+(δ-2*δ/N)=2*δ*(1-1/N)
  field_simp; ring

/-- Any event's probability moves by at most the high-plane rejection fraction. -/
theorem event_distance (u v δ : ℚ) (hu : 0≤u ∧ u≤1) (hv : 0≤v ∧ v≤1) (hd : 0≤δ) :
    |(1-δ)*u+δ*v-u| ≤ δ := by
  rw [show (1-δ)*u+δ*v-u=δ*(v-u) by ring,abs_mul,abs_of_nonneg hd]
  exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) hd).trans_eq (mul_one _)

/-- The probability union bound applies to the actual addresses even when many positions reuse a group. -/
theorem sum_address_fee (δ : ℚ) (f : Fin (2^37) → Fin 121 → ℚ)
    (h : ∀ p g, f p g ≤ δ) : (∑ p, ∑ g, f p g) ≤ (121*2^37:ℚ)*δ := by
  calc
    _ ≤ ∑ _p : Fin (2^37), ∑ _g : Fin 121, δ := by
      apply Finset.sum_le_sum; intro p _; apply Finset.sum_le_sum; intro g _; exact h p g
    _ = _ := by simp; ring

#print axioms exact_l1
#print axioms event_distance
#print axioms sum_address_fee
end F5Caps2837.PrivateGroup
end

section
namespace F5Caps2833.Frames
open Address
set_option autoImplicit false
set_option maxHeartbeats 1500000
abbrev TopSegment := ((Fin 5 × Fin 258) ⊕ Fin 24) ⊕ ((Fin 7 × Fin 258) ⊕ Fin 150)
def topBlocks : TopSegment ≃ Fin 3270 :=
  (Equiv.sumCongr ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv)
    ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv)).trans finSumFinEquiv

theorem deep_full (g : Fin 5) (i : Fin 258) :
    (topBlocks (.inl (.inl (g,i)))).val=g.val*258+i.val := by
   change i.val+258*g.val=_;omega
theorem deep_last (i : Fin 24) : (topBlocks (.inl (.inr i))).val=1290+i.val := rfl
theorem short_full (g : Fin 7) (i : Fin 258) :
   (topBlocks (.inr (.inl (g,i)))).val=1314+g.val*258+i.val := by
   change 1314+(i.val+258*g.val)=_;omega
theorem short_last (i : Fin 150) : (topBlocks (.inr (.inr i))).val=3120+i.val := by
   change 1314+(1806+i.val)=_;omega

abbrev Header := Fin 256 × Fin 16 × Fin (2^52)
def word0 (h : Header) : Nat := h.1.val + 256*h.2.1.val + 4096*h.2.2.val
theorem header_bounded (h : Header) : word0 h < 2^64 := by
  have:=h.1.isLt;have:=h.2.1.isLt;have:=h.2.2.isLt;unfold word0;omega
theorem header_inj : Function.Injective word0 := by
   rintro ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ ⟨⟨d,hd⟩,⟨e,he⟩,⟨f,hf⟩⟩ eq
   simp only [word0] at eq
   have h1 : a=d := by omega
   have h2 : b=e := by omega
   have h3 : c=f := by omega
   subst d;subst e;subst f;rfl

/-- Two words in every private hash frame. The other words hold the key and zeros. -/
def inputWords (h : Header) (site : Fin (2^64)) : Nat × Nat := (word0 h,site.val)
theorem frame_inj (h h' : Header) (t t' : Fin (2^64)) :
    inputWords h t = inputWords h' t' ↔ h=h' ∧ t=t' := by
  constructor
  · intro e;exact ⟨header_inj (congrArg Prod.fst e),Fin.ext (congrArg Prod.snd e)⟩
  · rintro ⟨rfl,rfl⟩;rfl

/-- At each complete position, charge each of its on-path lower-tree groups and guarded
forest groups. Distinct positions can request the same lower subtree. -/
def perPosition (p : Position) := if deep p then 121 else 123
theorem lower_group_counts :
    (1024*22+1024*22+512*21)/512+8+4=121 ∧
    (1024*23+1024*22+512*21)/512+8+4=123 := by decide
theorem full_group_budget : (∑ p : Position, perPosition p)+12 ≤ 170724950016*123+12 := by
  have point (p : Position) : perPosition p ≤ 123 := by unfold perPosition;split <;> decide
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ _p : Position, (123:Nat) := Finset.sum_le_sum (fun p _=>point p)
    _ = _ := by simp [Address.size]

#print axioms topBlocks
#print axioms header_inj
#print axioms full_group_budget
end F5Caps2833.Frames
end

section
namespace F5Caps2833.FrameSites
open Address Frames
set_option autoImplicit false
set_option maxHeartbeats 1500000
abbrev Lower := Fin 5 × Nat × Nat
/-- Each position requests two forest guard groups and three lower WOTS group streams.
The last two unused indices on the deep route repeat a real group for the finite cover. -/
def cover (p : Position) (slot : Fin 123) : Lower :=
 let j:=slot.val
 let b:=if deep p then 44 else 46
 if j<8 then (3,flat p,j)
 else if j<12 then (4,flat p,j-8)
 else if j<12+b then (0,(physical p 0).1,j-12)
 else if j<56+b then (1,(physical p 1).1,j-(12+b))
 else if j<77+b then (2,(physical p 2).1,j-(56+b))
 else (3,flat p,0)

def locate (z : Position × Fin 123) : Lower := cover z.1 z.2
abbrev Active := Set.range locate
noncomputable instance : Fintype Active := Fintype.ofFinite _
theorem covers (p : Position) (s : Fin 123) : cover p s∈Set.range locate :=
 ⟨(p,s),rfl⟩
theorem distinct_lower_bound : Fintype.card Active ≤ 170724950016*123 := by
   let f (z : Position × Fin 123) : Active := ⟨locate z,z,rfl⟩
   have h : Function.Surjective f := by rintro ⟨_,z,rfl⟩;exact ⟨z,rfl⟩
   simpa using Fintype.card_le_of_surjective f h

/-- Domain and epoch packed in the low twelve bits. Three WOTS layers and the two
guard epochs have five distinct codes; top WOTS is the sixth at 813. -/
def code : Fin 5 → Nat := ![45,301,557,1326,2862]
theorem code_bound (f : Fin 5) : code f<4096 ∧ code f ≠ 813 := by fin_cases f <;> decide
theorem code_inj : Function.Injective code := by
   intro i j h;fin_cases i <;> fin_cases j <;> first | rfl | contradiction

inductive CellID
 | nonTop (f : Fin 5) (tree group : Nat) (line : Fin 258)
 | top (segment : TopSegment)
def words : CellID → Nat × Nat
 | .nonTop f tree g j => (code f +4096*(258*g+j.val),tree)
 | .top seg => (813+4096*(topBlocks seg).val,0)

theorem frame_injective : Function.Injective words := by
  intro u v eq;cases u with
  | nonTop f a g i =>
    cases v with
    | nonTop h b k j =>
      have e:=congrArg Prod.fst eq;have t:=congrArg Prod.snd eq
      change code f+4096*(258*g+i.val)=code h+4096*(258*k+j.val) at e
      change a=b at t
      have hf:=(code_bound f).1;have hh:=(code_bound h).1;have hi:=i.isLt;have hj:=j.isLt
      have et:f=h:=code_inj (by omega)
      have eg:g=k:=by omega
      have ei:i=j:=Fin.ext (by omega)
      subst h;subst k;subst j;subst b;rfl
    | top sg =>
      have e:=congrArg Prod.fst eq
      change code f+4096*(258*g+i.val)=813+4096*(topBlocks sg).val at e
      have hb:=code_bound f;omega
  | top sg =>
    cases v with
    | nonTop f a g i =>
      have e:=congrArg Prod.fst eq
      change 813+4096*(topBlocks sg).val=code f+4096*(258*g+i.val) at e
      have hb:=code_bound f;omega
    | top s =>
      have e:=congrArg Prod.fst eq
      change 813+4096*(topBlocks sg).val=813+4096*(topBlocks s).val at e
      exact congrArg CellID.top (topBlocks.injective (Fin.ext (by omega)))

#print axioms distinct_lower_bound
#print axioms frame_injective
end F5Caps2833.FrameSites
end

section

namespace F5Caps2837.PrivateGroup
set_option autoImplicit false
set_option maxHeartbeats 1500000

abbrev Full (L R g K E : Nat) := Fin (L^g) × Fin (K*R^g+E)
abbrev Bad (L g E : Nat) := Fin (L^g) × Fin E

def bands {L R g K E : Nat} : Full L R g K E ≃ Raw L R g K ⊕ Bad L g E :=
  (Equiv.prodCongr (Equiv.refl _) finSumFinEquiv.symm).trans (Equiv.prodSumDistrib _ _ _)

def draw {L R g K E : Nat} (fallback : Targets L R g) (x : Full L R g K E) : Targets L R g :=
  Sum.elim decode (fun _ => fallback) (bands x)

theorem lower_band {L R g K E : Nat} (d : Targets L R g) (x : Raw L R g K) :
    draw d (x.1, Fin.castAdd E x.2) = decode x := by simp [draw,bands,Equiv.prodSumDistrib]

theorem upper_band {L R g K E : Nat} (d : Targets L R g) (x : Bad L g E) :
    draw d (x.1, Fin.natAdd (K*R^g) x.2) = d := by simp [draw,bands,Equiv.prodSumDistrib]

/-- Exact preimage size in the complete physical domain, including the all-zero fallback. -/
theorem point_count {L R g K E : Nat} (zero t : Targets L R g) :
    Fintype.card {x : Full L R g K E // draw zero x = t} =
      K + if zero=t then L^g*E else 0 := by
  let pred : Raw L R g K ⊕ Bad L g E → Prop := fun z => Sum.elim decode (fun _ => zero) z = t
  let e : {x : Full L R g K E // draw zero x = t} ≃ {z // pred z} := bands.subtypeEquiv (fun _ => Iff.rfl)
  rw [Fintype.card_congr (e.trans Equiv.subtypeSum), Fintype.card_sum]
  change Fintype.card {x : Raw L R g K // decode x = t} + Fintype.card {x : Bad L g E // zero=t} = _
  rw [joint_card]
  by_cases h : zero=t
  · simp [h,Bad]
  · simp [h]

/-- Marginal law of every 512-vector, valid for arbitrary moduli and alphabets. -/
theorem point_law {L R g K E : Nat} (hL : 0 < L) (hR : 0 < R) (hK : 0 < K)
    (zero t : Targets L R g) :
    (Fintype.card {x : Full L R g K E // draw zero x = t} : ℚ) / (Fintype.card (Full L R g K E) : ℚ) =
    fallbackMass zero ((E:ℚ)/(K*R^g+E:ℕ)) t := by
  rw [point_count]; simp only [Full,Fintype.card_prod,Fintype.card_fin,fallbackMass,Targets,Fintype.card_fun]
  push_cast
  have hL' : (0:ℚ) < L := by exact_mod_cast hL
  have hR' : (0:ℚ) < R := by exact_mod_cast hR
  have hden : 0 < (K:ℚ)*(R:ℚ)^g + E := by positivity
  by_cases h : zero=t
  · subst t; simp; push_cast; rw [mul_pow]; field_simp; ring
  · simp [h, Ne.symm h]; rw [mul_pow]; field_simp; ring

#print axioms lower_band
#print axioms upper_band
#print axioms point_law
end F5Caps2837.PrivateGroup
end

section

namespace F5Caps2837.PrivateGroup
set_option autoImplicit false

/-- A single sampled table can be used by arbitrary repeated requests and by observers of raw private SHA replies. -/
def tableEquiv {I : Type} {L R g K : Nat} :
    (I → Raw L R g K) ≃ (I → Fin K) × (I → Targets L R g) where
  toFun t := (fun i => (finProdFinEquiv.symm (t i).2).1, fun i => decode (t i))
  invFun t := fun i => encode (t.1 i) (t.2 i)
  left_inv t := funext (fun i => encode_decode (t i))
  right_inv t := by
    rcases t with ⟨cs,ys⟩
    apply Prod.ext
    · funext i; simp [encode]
    · funext i; exact decode_encode (cs i) (ys i)

theorem table_observation {I O : Type} {L R g K : Nat} (raw : I → Raw L R g K)
    (observe : (I → Raw L R g K) → O) :
    observe (fun i => encode ((tableEquiv raw).1 i) ((tableEquiv raw).2 i)) = observe raw :=
  congrArg observe (tableEquiv.symm_apply_apply raw)

def tableFiber {I : Type} {L R g K : Nat} (ys : I → Targets L R g) :
    {t : I → Raw L R g K // (fun i => decode (t i)) = ys} ≃ (I → Fin K) where
  toFun t := (tableEquiv t.val).1
  invFun cs := ⟨fun i => encode (cs i) (ys i), funext (fun i => decode_encode _ _)⟩
  left_inv := by
    rintro ⟨t,h⟩
    subst ys
    apply Subtype.ext
    exact funext (fun i => encode_decode _)
  right_inv cs := by
    funext i
    exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (cs i, finFunctionFinEquiv (fun j => high (ys i j))))

theorem all_vectors {I : Type} [Fintype I] [DecidableEq I] {L R g K : Nat} (ys : I → Targets L R g) :
    Fintype.card {t : I → Raw L R g K // (fun i => decode (t i)) = ys} = K^(Fintype.card I) := by
  rw [Fintype.card_congr (tableFiber ys),Fintype.card_fun,Fintype.card_fin]

#print axioms table_observation
#print axioms all_vectors
end F5Caps2837.PrivateGroup
end

section
namespace F5Caps2837.PrivateGroup
set_option autoImplicit false
set_option maxHeartbeats 1500000
abbrev World (L R g K E : Nat) := Full L R g K E × Targets L R g

/-- Swap the private target with fresh randomness on an accepted raw SHA table entry.
On an exceptional entry the spare target is already an independent uniform vector. -/
def swap {L R g K E : Nat} (w : World L R g K E) : World L R g K E :=
  match bands w.1 with
  | .inl raw => (bands.symm (.inl (encode ((finProdFinEquiv.symm raw.2).1) w.2)), decode raw)
  | .inr _ => w

theorem swap_twice {L R g K E : Nat} (w : World L R g K E) : swap (swap w) = w := by
  rcases w with ⟨x,y⟩
  rcases h : bands x with raw | bad
  · have hx : bands.symm (Sum.inl raw) = x := (Equiv.symm_apply_eq _).mpr h.symm
    simp only [swap,h,Equiv.apply_symm_apply,decode_encode]
    have hc : (finProdFinEquiv.symm (encode ((finProdFinEquiv.symm raw.2).1) y).2).1 =
        (finProdFinEquiv.symm raw.2).1 := by simp [encode]
    rw [hc,encode_decode,hx]
  · simp [swap,h]

def coupling {L R g K E : Nat} : World L R g K E ≃ World L R g K E :=
  ⟨swap,swap,swap_twice,swap_twice⟩

def assigned {L R g K E : Nat} (w : World L R g K E) : Targets L R g := (coupling w).2

def observed {L R g K E : Nat} (x : Full L R g K E) : Prop := ∃ raw, bands x = Sum.inl raw

theorem real_ideal {L R g K E : Nat} (fallback : Targets L R g) (w : World L R g K E)
    (h : observed w.1) : draw fallback w.1 = assigned w := by
  rcases h with ⟨raw,h⟩
  simp [draw,assigned,coupling,swap,h]

/-- Every finite or infinite address table can reuse the same SHA transcript, including public probes.
The inactive entries are well-defined even when an adaptive program never calls them. -/
def global {I : Type} {L R g K E : Nat} : (I → World L R g K E) ≃ (I → World L R g K E) where
  toFun w i := coupling (w i)
  invFun w i := coupling (w i)
  left_inv w := funext (fun i => swap_twice (w i))
  right_inv w := funext (fun i => swap_twice (w i))

theorem global_view {I O : Type} {L R g K E : Nat} (w : I → World L R g K E)
    (zero : Targets L R g) (run : (I → Full L R g K E) → (I → Targets L R g) → O)
    (h : ∀ i, observed (w i).1) :
    run (fun i => (w i).1) (fun i => draw zero (w i).1) =
      run (fun i => (w i).1) (fun i => assigned (w i)) :=
  congrArg _ (funext fun i => real_ideal zero (w i) (h i))

/-- The ideal label field is exactly an independently uniform table. Raw replies can still
be inspected in the same execution via the inverse sampling equivalence. -/
def assignedFiber {I : Type} {L R g K E : Nat} (t : I → Targets L R g) :
    {w : I → World L R g K E // (fun i => assigned (w i)) = t} ≃ (I → Full L R g K E) where
  toFun w i := (coupling (w.val i)).1
  invFun x := ⟨fun i => coupling (x i,t i), funext (fun i => congrArg Prod.snd (swap_twice (x i,t i)))⟩
  left_inv w := by
    apply Subtype.ext; funext i
    change coupling ((coupling (w.val i)).1,t i) = w.val i
    rw [← congrFun w.property i]; exact swap_twice (w.val i)
  right_inv x := funext (fun i => congrArg Prod.fst (swap_twice (x i,t i)))

theorem full_table_uniform {I : Type} [Fintype I] [DecidableEq I] {L R g K E : Nat}
    (t : I → Targets L R g) :
    Fintype.card {w : I → World L R g K E // (fun i => assigned (w i)) = t} =
      (Fintype.card (Full L R g K E))^(Fintype.card I) := by
  rw [Fintype.card_congr (assignedFiber t),Fintype.card_fun]

#print axioms swap_twice
#print axioms global_view
#print axioms full_table_uniform
end F5Caps2837.PrivateGroup
end

section

namespace F5Caps2837.PrivateGroup
set_option autoImplicit false
set_option maxHeartbeats 1500000
open scoped BigOperators Classical

/-- A raw entry outside its accepted band is exactly one high remainder, one free
low plane, and the spare uniform target. -/
def badEntry {L R g K E : Nat} (v : Bad L g E × Targets L R g) :
    {w : World L R g K E // ¬observed w.1} :=
  ⟨(bands.symm (.inr v.1),v.2), by rintro ⟨r,h⟩; rw [Equiv.apply_symm_apply] at h; contradiction⟩

noncomputable def exceptional {L R g K E : Nat} :
    {w : World L R g K E // ¬observed w.1} ≃ Bad L g E × Targets L R g := by
  refine (Equiv.ofBijective badEntry ⟨?_,?_⟩).symm
  · intro a b h
    apply Prod.ext
    · have h' := congrArg (fun z => bands (Subtype.val z).1) h
      simpa [badEntry] using h'
    · exact congrArg (fun z => (Subtype.val z).2) h
  · rintro ⟨⟨x,y⟩,hx⟩
    rcases h : bands x with r | b
    · exact (hx ⟨r,h⟩).elim
    · exact ⟨(b,y),Subtype.ext (Prod.ext (bands.symm_apply_eq.mpr h.symm) rfl)⟩

theorem single_exception {L R g K E : Nat} :
    Fintype.card {w : World L R g K E // ¬observed w.1} =
    L^g*E*(R*L)^g := by
  classical
  rw [Fintype.card_congr exceptional]
  simp [Bad,Targets,Fintype.card_prod,Fintype.card_fun]

/-- Every coupled execution, including a bounded adaptive verifier and signing oracle,
is an arbitrary observable of the single shared table. The tape law only needs a
per-address upper bound and may also sample the key, ordinary hash entries, and coins. -/
theorem adaptive_event {I Ω : Type} [Fintype I] [Fintype Ω] {L R g K E : Nat}
    (wt : Ω → ℚ) (hw : ∀ o, 0 ≤ wt o)
    (table : Ω → I → World L R g K E) (zero : Targets L R g)
    (test : Ω → (I → Full L R g K E) → (I → Targets L R g) → Bool)
    (δ : ℚ) (hfee : ∀ i, ∑ o, (if observed ((table o i).1) then 0 else wt o) ≤ δ) :
    (∑ o, if test o (fun i => (table o i).1) (fun i => draw zero (table o i).1) then wt o else 0) ≤
    (∑ o, if test o (fun i => (table o i).1) (fun i => assigned (table o i)) then wt o else 0) +
      (Fintype.card I : ℚ)*δ := by
  classical
  let e (o : Ω) (i : I) := if observed (table o i).1 then (0:ℚ) else wt o
  have ee (o : Ω) (i : I) : 0 ≤ e o i := by dsimp [e]; split <;> simp [hw]
  have total : (∑ o, ∑ i, e o i) ≤ (Fintype.card I : ℚ)*δ := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _i : I, δ := Finset.sum_le_sum (fun i _ => hfee i)
      _ = _ := by simp [nsmul_eq_mul]
  refine (le_trans ?_ (add_le_add_right total _))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro o _
  by_cases clean : ∀ i, observed (table o i).1
  · rw [global_view (table o) zero (test o) clean]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => ee o i)
  · obtain ⟨i,hi⟩ := Classical.not_forall.mp clean
    have hh := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset I)) => ee o j) (Finset.mem_univ i)
    simp only [e,hi,if_false] at hh
    split <;> split <;> linarith [hw o]

#print axioms single_exception
#print axioms adaptive_event
end F5Caps2837.PrivateGroup
end

section
namespace F5Caps2833.PacketLaw
open F5Caps2837.PrivateGroup
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 80000

abbrev Read (P L r g K E : Nat) := Fin ((K*r^g+E)*(P*L^g))
def unpack {P L r g K E : Nat} :
  Read P L r g K E ≃ Fin P × Full L r g K E where
 toFun u :=
   let a := (@finProdFinEquiv (K*r^g+E) (P*L^g)).symm u
   let b := (@finProdFinEquiv P (L^g)).symm a.2
   (b.1,(b.2,a.1))
 invFun v := finProdFinEquiv (v.2.2,finProdFinEquiv (v.1,v.2.1))
 left_inv u := by
   obtain ⟨⟨a,b⟩,rfl⟩ := (@finProdFinEquiv (K*r^g+E) (P*L^g)).surjective u
   obtain ⟨⟨c,d⟩,rfl⟩ := (@finProdFinEquiv P (L^g)).surjective b
   simp
 right_inv v := by simp

theorem raw_bits {P L r g K E : Nat} (u : Read P L r g K E) :
    (unpack u).2.1.val = (u.val%(P*L^g))%(L^g) ∧
    (unpack u).1.val = (u.val%(P*L^g))/(L^g) ∧
    (unpack u).2.2.val = u.val/(P*L^g) := ⟨rfl,rfl,rfl⟩

/-- Padding between the low and high planes multiplies each preimage count uniformly,
including every exceptional all-zero return. -/
theorem point_count {P L r g K E : Nat} (z t : Targets L r g) :
    Fintype.card {u : Read P L r g K E // draw z (unpack u).2=t} =
      P * (K + if z=t then L^g*E else 0) := by
   let e : {u : Read P L r g K E // draw z (unpack u).2=t} ≃
           Fin P × {s : Full L r g K E // draw z s=t} :=
     {toFun:=fun u=>((unpack u.val).1,⟨(unpack u.val).2,u.property⟩)
      invFun:=fun v=>⟨unpack.symm (v.1,v.2.val),by simpa using v.2.property⟩
      left_inv:=fun u=>Subtype.ext (unpack.symm_apply_apply u.val)
      right_inv:=fun v=>by simp}
   rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_fin,F5Caps2837.PrivateGroup.point_count]

inductive Shape | full | last44 | last296 deriving DecidableEq
def group : Shape → Nat | .full=>512 | .last44=>44 | .last296=>296
def padding : Shape → Nat | .full=>0 | .last44=>148 | .last296=>88
def highBits : Shape → Nat | .full=>8192 | .last44=>1024 | .last296=>4864
def blocks : Shape → Nat | .full=>258 | .last44=>24 | .last296=>150
abbrev L : Nat := 2^113
abbrev r : Nat := 36079
abbrev K (s : Shape) := 2^(highBits s) / r^(group s)
abbrev E (s : Shape) := 2^(highBits s) % r^(group s)

theorem sizes (s : Shape) :
   (2^256)^(blocks s) = (K s*r^group s+E s) * (2^padding s * L^group s) := by
  have eq : K s*r^group s+E s=2^highBits s := by
    rw [K,E,Nat.mul_comm (2^highBits s/_),Nat.div_add_mod]
  rw [eq]
  cases s <;> decide +kernel

abbrev Tape (s : Shape) := Fin (blocks s) → Fin (2^256)
def tape (s : Shape) : Tape s ≃ Read (2^padding s) L r (group s) (K s) (E s) :=
  finFunctionFinEquiv.trans (finCongr (sizes s))

theorem packet_fibers (s : Shape) (z t : Targets L r (group s)) :
   Fintype.card {raw : Tape s // draw z (unpack (tape s raw)).2=t} =
     2^(padding s)*(K s+if z=t then L^group s*E s else 0) := by
  let e := (tape s).subtypeEquiv (p:=fun raw=>draw z (unpack (tape s raw)).2=t)
    (q:=fun w=>draw z (unpack w).2=t) (fun _=>Iff.rfl)
  rw [Fintype.card_congr e,point_count]

#print axioms raw_bits
#print axioms packet_fibers
end F5Caps2833.PacketLaw
end

section
namespace F5Caps2833.PositionMass
open Address
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
abbrev Raw := Fin 137438953472 × Fin 2
def ordinal (s : Raw) : Nat :=
 if s.1.val<33285996544 then 2*s.1.val+s.2.val else s.1.val+33285996544

theorem deep_iff (p : Position) (hp : deep p) (s : Raw) :
  ordinal s=flat p ↔ s.1.val=flat p/2 ∧ s.2.val=flat p%2 := by
  have b := (local_deep p hp).2
  rw [(local_deep p hp).1] at b
  have u:=s.2.isLt
  unfold ordinal;split <;> omega

theorem short_iff (p : Position) (hp : ¬deep p) (s : Raw) :
   ordinal s=flat p ↔ s.1.val = flat p-33285996544 := by
  obtain ⟨e,b,c⟩:=local_short p hp
  have u:=s.2.isLt;unfold ordinal;split <;> omega

abbrev Digits (p : Position) := {s : Raw // ordinal s=flat p}
def deepEquiv (p : Position) (hp : deep p) : Digits p ≃ Fin 1 := by
  have h := (local_deep p hp).2
  rw [(local_deep p hp).1] at h
  let src : Raw := (⟨flat p/2,by omega⟩,⟨flat p%2,by omega⟩)
  have he : ordinal src=flat p := (deep_iff p hp src).mpr ⟨rfl,rfl⟩
  refine ⟨fun _=>0,fun _=>⟨src,he⟩,?_,fun _=>Subsingleton.elim _ _⟩
  intro s
  apply Subtype.ext;apply Prod.ext
  · exact Fin.ext ((deep_iff p hp s.val).mp s.property).1.symm
  · exact Fin.ext ((deep_iff p hp s.val).mp s.property).2.symm

def shortEquiv (p : Position) (hp : ¬deep p) : Digits p ≃ Fin 2 := by
  obtain ⟨e,b,c⟩:=local_short p hp
  let x : Fin 137438953472 := ⟨loc p,c⟩
  have sub : x.val=flat p-33285996544 := by rw [e,Nat.add_sub_cancel]
  refine ⟨fun s=>s.val.2,fun j=>⟨(x,j),(short_iff p hp _).mpr sub⟩,?_,fun _=>rfl⟩
  intro s;apply Subtype.ext;apply Prod.ext
  · exact Fin.ext (sub.trans ((short_iff p hp s.val).mp s.property).symm)
  · rfl

theorem site_fibers (p : Position) : Fintype.card (Digits p) = if deep p then 1 else 2 := by
  by_cases hp : deep p
  · rw [if_pos hp,Fintype.card_congr (deepEquiv p hp),Fintype.card_fin]
  · rw [if_neg hp,Fintype.card_congr (shortEquiv p hp),Fintype.card_fin]

def gate (p : Position) : Nat := if deep p then 2367 else 1484
abbrev Gated (p : Position) := {s : Fin 134217728 × Raw //
    s.1.val<gate p ∧ ordinal s.2=flat p}

theorem gated_fibers (p : Position) : Fintype.card (Gated p) = if deep p then 2367 else 2968 := by
  have hbound : gate p≤134217728 := by unfold gate;split <;> omega
  let e : Gated p ≃ Fin (gate p) × Digits p :=
    {toFun:=fun s => (⟨s.val.1.val,s.property.1⟩,⟨s.val.2,s.property.2⟩)
     invFun:=fun s => ⟨(⟨s.1.val,lt_of_lt_of_le s.1.isLt hbound⟩,s.2.val),s.1.isLt,s.2.property⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl}
  rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_fin,site_fibers,gate]
  split <;> rfl

abbrev totalAccepted : Nat := 66571993088*2367+104152956928*2968
theorem accepted_rate : (totalAccepted:ℚ)/2^65=217325/17179869184 := by decide +kernel
theorem conditional_mass (p : Position) :
   (Fintype.card (Gated p):ℚ)/totalAccepted =
     (if deep p then (151488:ℚ)/217325 else 189952/217325)/2^37 := by
  rw [gated_fibers];split <;> decide +kernel
#print axioms site_fibers
#print axioms gated_fibers
#print axioms conditional_mass
end F5Caps2833.PositionMass
end
