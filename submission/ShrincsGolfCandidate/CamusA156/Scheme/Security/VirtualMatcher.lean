-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.Upstream.MatchBase
import ShrincsGolfCandidate.CamusA156.Scheme.Security.OfferFresh
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.GuardedRoots
import ShrincsGolfCandidate.Upstream.MatchPairs
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.MatchCheckTail
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.MatchCheckS0
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.MatchCheckS1
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.MatchCheckS2
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.MatchCheckS4
import ShrincsGolfCandidate.Upstream.MatchPgf
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 1000000
section
noncomputable section
namespace A156.Virtual
open A156.Flow A156.Sampling A156.Window
open ShrincsGolfCandidate.Match Finset
theorem answer_card : Fintype.card Answer=2^256:=by
 exact (Fintype.card_congr (BitVec.equivFin.toEquiv : Answer ≃ Fin (2^256))).trans (Fintype.card_fin _)
def residue (b : Nat) (x : Node) : Fin (2^b) :=
 ⟨x.toNat % 2^b,Nat.mod_lt _ (by positivity)⟩
theorem toNat_project (v : Answer) : (project 120 v).toNat =
  v.toNat%2^120 + v.toNat/2^128 % 2^64 % 156 * 2^120:=by
 rw [project,BitVec.toNat_ofNat]
 apply Nat.mod_eq_of_lt
 have:=Nat.mod_lt v.toNat (show 0 < 2^120 by decide)
 have:=Nat.mod_lt (v.toNat/2^128%2^64) (show 0 < 156 by decide)
 omega
open Finset in
theorem bal_residue {b : Nat} (hb : b ≤ 120) : Bal fun v : Answer=>residue b (project 120 v):=by
  have hp : 2 ^ (256 - b) * 2 ^ b=2 ^ 256:=by rw [← pow_add]; congr 1; omega
  let e : Fin (2 ^ (256 - b)) × Fin (2 ^ b) ≃ Answer:=(finProdFinEquiv.trans (finCongr hp)).trans BitVec.equivFin.symm.toEquiv
  have he : ∀ x,residue b (project 120 (e x))=x.2:=by
    intro x
    apply Fin.ext
    have hx : (e x).toNat=x.2.1 + 2 ^ b * x.1.1:=rfl
    show (project 120 (e x)).toNat % 2 ^ b=x.2.1
    rw [toNat_project,hx]
    obtain ⟨d,hd⟩ : 2 ^ b ∣ 2 ^ 120:=pow_dvd_pow 2 hb
    have : ∀ u w : Nat,(u % 2 ^ 120 + w * 2 ^ 120) % 2 ^ b=u % 2 ^ b:=fun u w=>by
      rw [Nat.add_mod,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hb),Nat.mod_eq_zero_of_dvd ((pow_dvd_pow 2 hb).mul_left w),Nat.add_zero,Nat.mod_mod]
    rw [this,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt x.2.2]
  intro r
  have : #{v : Answer | residue b (project 120 v)=r} = #{x : Fin (2 ^ (256 - b)) × Fin (2 ^ b) | x.2=r}:=by
    refine (card_equiv e fun x => ?_).symm
    simp only [mem_filter,mem_univ,true_and,he]
  rw [this, show ({x : Fin (2 ^ (256 - b)) × Fin (2 ^ b) | x.2 = r} : Finset _) = univ ×ˢ {r} by ext x; simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton], card_product, card_univ, card_singleton,
    Fintype.card_fin,Fintype.card_fin,answer_card,mul_one,hp]
open Finset in
theorem share_merkle (y : Node) : (#{v : Answer | project 120 v=y} : ℝ) ≤ 1 / 2 ^ 126 * Fintype.card Answer:=by
  have h1 : #{v : Answer | project 120 v=y} ≤ #(range (2 ^ 8) ×ˢ (range (2 ^ 57) ×ˢ range (2 ^ 64))):=by
    refine card_le_card_of_injOn (fun v=>(v.toNat / 2 ^ 120 % 2 ^ 8,v.toNat / 2 ^ 128 % 2 ^ 64 / 156,v.toNat / 2 ^ 192)) (fun v _ => ?_) fun v hv w hw e => ?_
    · have:=v.isLt
      simp only [coe_product,Set.mem_prod,coe_range,Set.mem_Iio]
      omega
    · simp only [coe_filter,mem_univ,true_and,Set.mem_ofPred_eq] at hv hw
      have e1:=congrArg BitVec.toNat (hv.trans hw.symm)
      rw [toNat_project,toNat_project] at e1
      simp only [Prod.mk.injEq] at e e1
      apply BitVec.eq_of_toNat_eq
      omega
  rw [card_product,card_product,card_range,card_range,card_range] at h1
  rw [answer_card]
  calc (#{v : Answer | project 120 v = y} : ℝ) ≤ ((2 ^ 8 * (2 ^ 57 * 2 ^ 64) : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ _:=by norm_num
theorem agreement (b : Nat) (x y : Node) :
  A156.Frozen.agree b x y=true ↔ residue b x=residue b y:=by
 simp [A156.Frozen.agree,residue,Fin.ext_iff]
theorem no_bits (m n : ℕ) (fit : n ≤ m*m) : pT (Fin (2^0)) m m n=0:=by
 have z : ∀ i j,n ≤ i * j→ pT (Fin (2 ^ 0)) i j n=0:=by
  intro i j hij
  have : ∀ p : (Fin i→ Fin (2 ^ 0)) × (Fin j→ Fin (2 ^ 0)),cnt p.1 p.2=i * j:=by
   intro p
   have e : ∀ q : Fin i × Fin j,p.1 q.1=p.2 q.2:=fun q=>Subsingleton.elim (α := Fin 1) _ _
   simp [cnt,e]
  rw [pT,pr_congr (Q:=fun _=>False) fun p=>by rw [this]; simpa using hij]
  simp [pr]
 exact z m m fit
theorem checker (b n t m z f e : Nat) (p : MatchCheck.check b n t m z f e=true) :
  Num.check b n t m z f e=true:=by
 have exp (x d j a : Nat) : Num.expU x d j a=MatchCheck.expU x d j a:=by
  induction d generalizing j a with
  | zero=>rfl
  | succ d ih=>rw [Num.expU,MatchCheck.expU,ih] ; rfl
 have phi (d k a y : Nat) : Num.phiU m z f d k a y=MatchCheck.phiU m z f d k a y:=by
  induction d generalizing k a y with
  | zero=>rw [Num.phiU,MatchCheck.phiU,exp] ; rfl
  | succ d ih=>rw [Num.phiU,MatchCheck.phiU,exp,ih] ; rfl
 have lower (u d j a : Nat) : Num.exL u d j a=MatchCheck.exL u d j a:=by
  induction d generalizing j a with
  | zero=>rfl
  | succ d ih=>rw [Num.exL,MatchCheck.exL,ih] ; rfl
 have pow (d u : Nat) : Num.powU d u=MatchCheck.powU d u:=by
  induction d generalizing u with
  | zero=>rfl
  | succ d ih=>rw [Num.powU,MatchCheck.powU,ih] ; rfl
 unfold Num.check
 dsimp only
 rw [lower,phi,pow]
 exact p
theorem checked (b n t m z f e : Nat) (p : MatchCheck.check b n t m z f e=true) :
  pT (Fin (2^b)) n n (t+1) ≤ 1/2^e:=by
 refine (Num.check_sound _ _ _ _ _ _ _ (checker _ _ _ _ _ _ _ p)).trans ?_
 rw [pow_add]
 field_simp
 norm_num
end A156.Virtual
end
end
section
noncomputable section
namespace A156.Virtual
open A156.Flow A156.Window A156.Sampling A156.Frozen
open ShrincsGolfCandidate.Match
open ShrincsGolfCandidate.Match.Shp (Orc)
theorem pair_values (b : Nat) (L R : List VT) :
  (pairs b L R).map (Prod.map VT.val VT.val) =
   prs (eqr (residue b)) (L.map VT.val) (R.map VT.val):=by
 have rel : eqr (residue b)=agree b:=by
  funext x y
  apply Bool.eq_iff_iff.mpr
  simpa only [eqr,decide_eq_true_eq] using (agreement b x y).symm
 rw [prs_map,rel]
 rfl
theorem full_pairs {b n : Nat} {l r : Shp}
    (o : Orc Node Answer (.join b n l r)) (L R : List VT)
    (left : L.map VT.val=luv (project 120) residue l o.1)
    (right : R.map VT.val=luv (project 120) residue r o.2)
    (ok : Fulln (scan (project 120) residue) (.join b n l r) o) :
    n ≤ (pairs b L R).length:=by
  have h:=Fulln.card _ ok
  change n ≤ (sel (project 120) residue (.join b n l r) o).toFinset.card at h
  rw [sel_join,← left,← right,← pair_values] at h
  have k := (h.trans (List.toFinset_card_le _)).trans (List.length_take_le' _ _)
  change n ≤ ((pairs b L R).map (Prod.map VT.val VT.val)).length at k
  rw [List.length_map] at k
  exact k
end A156.Virtual
end
end
section
noncomputable section
namespace A156.Virtual
open A156.Flow A156.Sampling A156.Window
open ShrincsGolfCandidate.Match Finset
def shape : A156.Frozen.Tr→ Shp
 | .tip r => .tip r
 | .join b n l r => .join b n (shape l) (shape r)
theorem cap (t : A156.Frozen.Tr) : (shape t).cap=t.cap:=by cases t <;> rfl
def fee (b m n u : ℕ) : Prop:=pT (Fin (2^b)) m m n +
 ((2*m : ℕ) : ℝ)^2 * (1/2^126) ≤ (u : ℝ)/2^200
def Priced (s : Shp) (u : ℕ) : Prop :=
 s.WF∧BalAt (project 120) residue s∧errG (1/2^126) s ≤ (u : ℝ)/2^200
theorem leaf (r : ℕ) : Priced (.tip r) 0:=by
 exact ⟨trivial,trivial,by simp [errG]⟩
theorem join {l r : Shp} {b m n u x y : ℕ}
    (lp : Priced l x) (rp : Priced r y) (f : fee b m n u)
    (e : l.cap = m) (e' : r.cap = m) (mn : 0 < m) (nn : 0 < n) (hb : b ≤ 120) :
    Priced (.join b n l r) (x+y+u):=by
  refine ⟨⟨nn,e.symm ▸ mn,e.trans e'.symm,lp.1,rp.1⟩,
    ⟨bal_residue hb,lp.2.1,rp.2.1⟩,?_⟩
  rw [errG,e,Nat.cast_add,Nat.cast_add,add_div,add_div]
  exact add_le_add (add_le_add lp.2.2 rp.2.2) f
def fail (t : A156.Frozen.Tr) :=
 pr (fun o : Shp.Orc Node Answer (shape t) => ¬ Goodn (project 120) residue (shape t) o)
theorem bound {t : A156.Frozen.Tr} {u k : ℕ} (q : Priced (shape t) u)
    (small : (u : ℝ)/2^200 ≤ 1 / 2^k) : fail t ≤ 1/2^k :=
  (good_fail (project 120) residue (1/2^126) share_merkle (shape t) q.1 q.2.1).trans
    (q.2.2.trans small)
end A156.Virtual
end
end
section
noncomputable section
namespace A156.Virtual
open A156.Flow A156.Sampling A156.Window
open ShrincsGolfCandidate.Match
open ShrincsGolfCandidate.Match.Shp (Orc)
def CleanLists : ∀ s : Shp,Orc Node Answer s→ Prop
 | .tip _,_=>True
 | .join _ _ l r,o =>
  (CleanLists l o.1.1∧CleanLists r o.2.1) ∧
  (vls (project 120) residue l o.1).Nodup ∧
  (vls (project 120) residue r o.2).Nodup
def Ready (A : Scan (project 120) residue) (s : Shp) (o : Orc Node Answer s) :=
 CleanLists s o∧Fulln A s o
theorem clean_inputs : ∀ {s : Shp} {o : Orc Node Answer s},CleanLists s o→
    (lst (project 120) residue s o).Nodup
  | .tip _,_,_=>List.nodup_finRange _
  | .join _ _ _ _,_,h =>
    (disc_nodup _ _ _ h.2.1 h.2.2 _).sublist (List.take_sublist _ _)
end A156.Virtual
end
end
section
noncomputable section
namespace A156.Virtual
open A156.Flow A156.Sampling A156.Window
open ShrincsGolfCandidate.Match Finset
open ShrincsGolfCandidate.Match.Shp (Orc Inp)
open scoped Classical
def errClean : Shp→ ℝ
 | .tip _=>0
 | .join _ _ l r =>
   errClean l + errClean r + ((2*l.cap : ℕ) : ℝ)^2 * (1/2^126)
theorem two_lists {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {x : List I} {y : List J} {m : ℕ}
    (nx : x.Nodup) (ny : y.Nodup) (hx : x.length ≤ m) (hy : y.length ≤ m) :
    pr (fun h : I ⊕ J→ Answer =>
      ¬ ((x.map (fun i=>project 120 (h (Sum.inl i)))).Nodup ∧
        (y.map (fun j=>project 120 (h (Sum.inr j)))).Nodup)) ≤
      ((2*m : ℕ) : ℝ)^2 * (1/2^126):=by
  let U:=x.toFinset.disjSum y.toFinset
  have hU : U.card ≤ 2*m:=by
    unfold U
    rw [card_disjSum,List.toFinset_card_of_nodup nx,
      List.toFinset_card_of_nodup ny,two_mul]
    exact Nat.add_le_add hx hy
  have hd : U.offDiag.card ≤ (2*m)^2:=by
    rw [offDiag_card,sq]
    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul hU hU)
  have κ0 : (0:ℝ) ≤ 1/2^126:=by positivity
  refine (pr_mono (Q:=fun h : I ⊕ J→ Answer =>
    ∃ a ∈ U.offDiag,project 120 (h a.1)=project 120 (h a.2)) ?_).trans ?_
  · intro h hn
    by_contra no
    apply hn
    constructor
    · apply List.Nodup.map_on _ nx
      intro i hi j hj e
      by_contra ne
      exact no ⟨(Sum.inl i,Sum.inl j),mem_offDiag.mpr
        ⟨inl_mem_disjSum.mpr (List.mem_toFinset.mpr hi),
          inl_mem_disjSum.mpr (List.mem_toFinset.mpr hj),fun h=>ne (Sum.inl.inj h)⟩,e⟩
    · apply List.Nodup.map_on _ ny
      intro i hi j hj e
      by_contra ne
      exact no ⟨(Sum.inr i,Sum.inr j),mem_offDiag.mpr
        ⟨inr_mem_disjSum.mpr (List.mem_toFinset.mpr hi),
          inr_mem_disjSum.mpr (List.mem_toFinset.mpr hj),fun h=>ne (Sum.inr.inj h)⟩,e⟩
  · refine (pr_exists _ _ (1/2^126) fun a ha => ?_).trans
      (mul_le_mul_of_nonneg_right ?_ κ0)
    · obtain ⟨_,_,ne⟩:=mem_offDiag.mp ha
      have s:=pr_coord_le (project 120) _ share_merkle a.1
        (fun h=>project 120 (h a.2)) (fun _=>True)
        (fun h v=>by simp [Function.update_of_ne ne.symm]) (fun _ _=>Iff.rfl)
      simp only [and_true] at s
      exact s.trans (mul_le_of_le_one_right κ0 (pr_le_one _))
    · exact_mod_cast hd
theorem clean_fail : ∀ (s : Shp),s.WF→
  pr (fun o : Orc Node Answer s => ¬ CleanLists s o) ≤ errClean s
 | .tip _,_=>by
  rw [pr_congr (Q:=fun _=>False) fun o=>by simp [CleanLists]]
  simp [pr,errClean]
 | .join b n l r,hw=>by
  obtain ⟨_,_,eq,hl,hr⟩:=hw
  refine pr_join b n l r _ _ (fun o =>
   (vls (project 120) residue l o.1).Nodup ∧
   (vls (project 120) residue r o.2).Nodup) _ _ _
   (clean_fail l hl) (clean_fail r hr) (by positivity) fun s a d => ?_
  exact two_lists (clean_inputs a) (clean_inputs d)
   (lst_le _ _ _ _) ((lst_le _ _ _ _).trans_eq eq.symm)
end A156.Virtual
end
end
section
open Finset BigOperators
namespace ShrincsGolfCandidate.Match
open Shp
def tries {ι V : Type*} (A : V→ Bool) (f : ι → V) : List ι → ℕ
  | []=>0
  | i :: I=>if A (f i) then 1 else tries A f I + 1
section
variable {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V] (π : V→ N) (res : ∀ b,N→ Fin (2 ^ b)) (A : V→ Bool)
def lzyU (s : Shp) (p : Orc N V s × (Inp N s→ V)) : ℕ := tries A p.2 (lst π res s p.1) + lzy π res s (tries A p.2 (lst π res s p.1)) p.1
open Classical in
noncomputable def MoU (z : ℝ) (s : Shp) : ℝ := 𝔼 p : Orc N V s × (Inp N s→ V),if Goodn π res s p.1 then z ^ lzyU π res A s p else 0
end
end ShrincsGolfCandidate.Match
namespace A156.Matcher
open A156.Flow A156.Sampling A156.Window
def accept (l : Layer) (nd : Node) (a : Answer) : Bool:=decide (judge l nd a = .take)
noncomputable def selectedRate (l : Layer) (nd : Node) (z : ℝ) (t : A156.Frozen.Tr) :=
 ShrincsGolfCandidate.Match.MoU (project 120) Virtual.residue (accept l nd) z (Virtual.shape t) +
 Virtual.fail t * z ^ (t.hard + limit l)
end A156.Matcher
end
section
set_option Elab.async false
set_option maxErrors 4
noncomputable section
namespace A156.Virtual
open A156.Flow A156.Sampling A156.Window
open ShrincsGolfCandidate.Match
theorem fee_s0_0 : fee 6 8077 1008600 0x1000000000000003e373a90000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 6 8077 1008599 1016382 4074 591 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_0)) _).trans ?_
 norm_num
theorem fee_s0_1 : fee 9 2132 8077 0x1000000000000000455b900000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 9 2132 8076 23658 3771 53 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_1)) _).trans ?_
 norm_num
theorem fee_s0_2 : fee 8 810 2132 0x10000000000000000a02e40000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 8 810 2131 19835 3532 50 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_2)) _).trans ?_
 norm_num
theorem fee_s0_3 : fee 7 375 810 0x10000000000000000225510000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 7 375 809 20532 3305 50 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_3)) _).trans ?_
 norm_num
theorem fee_s0_4 : fee 6 195 375 0x10000000000000000094890000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 6 195 374 23744 3136 53 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_4)) _).trans ?_
 norm_num
theorem fee_s0_5 : fee 4 82 195 0x1000000000000000001a440000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 82 194 46967 3250 68 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_5)) _).trans ?_
 norm_num
theorem fee_s0_6 : fee 4 63 82 0x1000000000000000000f810000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 63 81 35356 2899 61 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_6)) _).trans ?_
 norm_num
theorem fee_s0_z63 : fee 0 8 63 0x400000000000000000001:=by
 unfold fee
 rw [no_bits 8 63 (by decide)]
 norm_num
theorem fee_s1_0 : fee 6 8194 1037500 0x400000000000040080040000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 6 8194 1037499 1073716 4073 621 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_0)) _).trans ?_
 norm_num
theorem fee_s1_1 : fee 9 2153 8194 0x4000000000000046bb110000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 9 2153 8193 24309 3757 53 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_1)) _).trans ?_
 norm_num
theorem fee_s1_2 : fee 8 818 2153 0x400000000000000a35c40000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 8 818 2152 20393 3513 50 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_2)) _).trans ?_
 norm_num
theorem fee_s1_3 : fee 7 380 818 0x400000000000000234100000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 7 380 817 21192 3285 51 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_3)) _).trans ?_
 norm_num
theorem fee_s1_4 : fee 6 199 380 0x40000000000000009ab10000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 6 199 379 24672 3119 53 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_4)) _).trans ?_
 norm_num
theorem fee_s1_5 : fee 5 114 199 0x400000000000000032c40000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 5 114 198 30799 3033 58 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_5)) _).trans ?_
 norm_num
theorem fee_s1_6 : fee 3 56 114 0x40000000000000000c400000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 3 56 113 65448 3302 79 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_6)) _).trans ?_
 norm_num
theorem fee_s1_7 : fee 4 59 56 0x40000000000000000d990000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 59 55 32893 2717 59 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_7)) _).trans ?_
 norm_num
theorem fee_s1_z59 : fee 0 8 59 0x400000000000000000001:=by
 unfold fee
 rw [no_bits 8 59 (by decide)]
 norm_num
theorem fee_s1_z56 : fee 0 8 56 0x400000000000000000001:=by
 unfold fee
 rw [no_bits 8 56 (by decide)]
 norm_num
theorem fee_s2_0 : fee 5 7044 1533400 0x2000000000002f51c100000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 5 7044 1533399 2013115 4081 1103 51 (checker _ _ _ _ _ _ _ MatchCheck.s2_0)) _).trans ?_
 norm_num
theorem fee_s2_1 : fee 9 2008 7044 0x20000000000003d86400000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 9 2008 7043 22890 3722 52 51 (checker _ _ _ _ _ _ _ MatchCheck.s2_1)) _).trans ?_
 norm_num
theorem fee_s2_2 : fee 8 797 2008 0x200000000000009b1490000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 8 797 2007 20209 3473 50 51 (checker _ _ _ _ _ _ _ MatchCheck.s2_2)) _).trans ?_
 norm_num
theorem fee_s2_3 : fee 7 379 797 0x20000000000000231190000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 7 379 796 21474 3255 51 51 (checker _ _ _ _ _ _ _ MatchCheck.s2_3)) _).trans ?_
 norm_num
theorem fee_s2_4 : fee 6 202 379 0x2000000000000009f640000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 6 202 378 25458 3098 54 51 (checker _ _ _ _ _ _ _ MatchCheck.s2_4)) _).trans ?_
 norm_num
theorem fee_s2_5 : fee 5 117 202 0x20000000000000035790000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 5 117 201 31940 3029 58 51 (checker _ _ _ _ _ _ _ MatchCheck.s2_5)) _).trans ?_
 norm_num
theorem fee_s2_6 : fee 4 74 117 0x20000000000000015640000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 74 116 42311 3049 65 51 (checker _ _ _ _ _ _ _ MatchCheck.s2_6)) _).trans ?_
 norm_num
theorem fee_s2_z74 : fee 0 9 74 0x510000000000000000001:=by
 unfold fee
 rw [no_bits 9 74 (by decide)]
 norm_num
theorem fee_s3_0 : fee 19 7183 1 0x31348e10001000000000000000:=by
 unfold fee
 refine (add_le_add_left (Caps.ckRoot_sound 19 7183 0xfc843f2fd9aa66a0 140 (by decide +kernel)) _).trans ?_
 norm_num
theorem fee_s3_1 : fee 8 1492 7183 0x21f7900001000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 8 1492 7182 44464 3642 66 140 (checker _ _ _ _ _ _ _ MatchCheck.s3_1)) _).trans ?_
 norm_num
theorem fee_s3_2 : fee 7 543 1492 0x47fc10001000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 7 543 1491 35658 3319 61 140 (checker _ _ _ _ _ _ _ MatchCheck.s3_2)) _).trans ?_
 norm_num
theorem fee_s3_3 : fee 6 274 543 0x125440001000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 6 274 542 38639 3129 63 140 (checker _ _ _ _ _ _ _ MatchCheck.s3_3)) _).trans ?_
 norm_num
theorem fee_s3_4 : fee 4 134 274 0x46240001000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 134 273 78624 3381 87 140 (checker _ _ _ _ _ _ _ MatchCheck.s3_4)) _).trans ?_
 norm_num
theorem fee_s3_5 : fee 4 115 134 0x33a90001000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 115 133 65593 3172 80 140 (checker _ _ _ _ _ _ _ MatchCheck.s3_5)) _).trans ?_
 norm_num
theorem fee_s3_6 : fee 4 112 115 0x31000001000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 112 114 63473 3123 78 140 (checker _ _ _ _ _ _ _ MatchCheck.s3_6)) _).trans ?_
 norm_num
theorem fee_s3_z112 : fee 0 12 112 0x900000000000000000001:=by
 unfold fee
 rw [no_bits 12 112 (by decide)]
 norm_num
theorem fee_s3_z115 : fee 0 12 115 0x900000000000000000001:=by
 unfold fee
 rw [no_bits 12 115 (by decide)]
 norm_num
theorem fee_s4_0 : fee 6 6752 704100 0x80000000000000002b7a4000000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 6 6752 704099 842547 4070 500 33 (checker _ _ _ _ _ _ _ MatchCheck.s4_0)) _).trans ?_
 norm_num
theorem fee_s4_1 : fee 9 1953 6752 0x100000000000000003a33410000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 9 1953 6751 21354 3757 51 36 (checker _ _ _ _ _ _ _ MatchCheck.s4_1)) _).trans ?_
 norm_num
theorem fee_s4_2 : fee 8 775 1953 0x10000000000000000092a310000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 8 775 1952 18701 3527 49 36 (checker _ _ _ _ _ _ _ MatchCheck.s4_2)) _).trans ?_
 norm_num
theorem fee_s4_3 : fee 4 136 775 0x100000000000000000048400000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 136 774 79292 3637 88 36 (checker _ _ _ _ _ _ _ MatchCheck.s4_3)) _).trans ?_
 norm_num
theorem fee_s4_4 : fee 4 71 136 0x100000000000000000013b10000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 71 135 40059 3120 64 36 (checker _ _ _ _ _ _ _ MatchCheck.s4_4)) _).trans ?_
 norm_num
theorem fee_s4_z71 : fee 0 28 71 0x3100000000000000000001:=by
 unfold fee
 rw [no_bits 28 71 (by decide)]
 norm_num
theorem fee_s4_z775 : fee 0 28 775 0x3100000000000000000001:=by
 unfold fee
 rw [no_bits 28 775 (by decide)]
 norm_num
theorem fee_s4_z136 : fee 0 28 136 0x3100000000000000000001:=by
 unfold fee
 rw [no_bits 28 136 (by decide)]
 norm_num
def s0 : Shp := .tip 8
theorem s0_ok : Priced s0 0:=leaf 8
def s1 : Shp := .join 0 63 s0 s0
theorem s1_ok : Priced s1 0x400000000000000000001 :=
 join s0_ok s0_ok fee_s0_z63 rfl rfl (by decide) (by decide) (by decide)
def s2 : Shp := .join 4 82 s1 s1
theorem s2_ok : Priced s2 0x10000000000000000010010000000000000000002 :=
 join s1_ok s1_ok fee_s0_6 rfl rfl (by decide) (by decide) (by decide)
def s3 : Shp := .join 4 195 s2 s2
theorem s3_ok : Priced s3 0x3000000000000000003a460000000000000000004 :=
 join s2_ok s2_ok fee_s0_5 rfl rfl (by decide) (by decide) (by decide)
def s4 : Shp := .join 6 375 s3 s3
theorem s4_ok : Priced s4 0x70000000000000000109150000000000000000008 :=
 join s3_ok s3_ok fee_s0_4 rfl rfl (by decide) (by decide) (by decide)
def s5 : Shp := .join 7 810 s4 s4
theorem s5_ok : Priced s5 0xf00000000000000004377b0000000000000000010 :=
 join s4_ok s4_ok fee_s0_3 rfl rfl (by decide) (by decide) (by decide)
def s6 : Shp := .join 8 2132 s5 s5
theorem s6_ok : Priced s6 0x1f0000000000000001271da0000000000000000020 :=
 join s5_ok s5_ok fee_s0_2 rfl rfl (by decide) (by decide) (by decide)
def s7 : Shp := .join 9 8077 s6 s6
theorem s7_ok : Priced s7 0x3f0000000000000006a3f440000000000000000040 :=
 join s6_ok s6_ok fee_s0_1 rfl rfl (by decide) (by decide) (by decide)
def s8 : Shp := .join 6 1008600 s7 s7
theorem s8_ok : Priced s8 0x7f000000000000004b7f2310000000000000000080 :=
 join s7_ok s7_ok fee_s0_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_0 : shape (Frozen.htShape 0)=s8:=by rfl
theorem price_0 : Priced (shape (Frozen.htShape 0)) 0x7f000000000000004b7f2310000000000000000080:=by
 rw [exact_0]
 exact s8_ok
theorem ideal_0 : fail (Frozen.htShape 0) ≤ 1/2^33 :=
 bound price_0 (by norm_num)
def s9 : Shp := .join 0 59 s0 s0
theorem s9_ok : Priced s9 0x400000000000000000001 :=
 join s0_ok s0_ok fee_s1_z59 rfl rfl (by decide) (by decide) (by decide)
def s10 : Shp := .join 4 56 s9 s9
theorem s10_ok : Priced s10 0x40000000000000000e190000000000000000002 :=
 join s9_ok s9_ok fee_s1_7 rfl rfl (by decide) (by decide) (by decide)
def s11 : Shp := .join 3 114 s10 s10
theorem s11_ok : Priced s11 0xc00000000000000028720000000000000000004 :=
 join s10_ok s10_ok fee_s1_6 rfl rfl (by decide) (by decide) (by decide)
def s12 : Shp := .join 5 199 s11 s11
theorem s12_ok : Priced s12 0x1c00000000000000083a80000000000000000008 :=
 join s11_ok s11_ok fee_s1_5 rfl rfl (by decide) (by decide) (by decide)
def s13 : Shp := .join 6 380 s12 s12
theorem s13_ok : Priced s13 0x3c000000000000001a2010000000000000000010 :=
 join s12_ok s12_ok fee_s1_4 rfl rfl (by decide) (by decide) (by decide)
def s14 : Shp := .join 7 818 s13 s13
theorem s14_ok : Priced s14 0x7c00000000000000578120000000000000000020 :=
 join s13_ok s13_ok fee_s1_3 rfl rfl (by decide) (by decide) (by decide)
def s15 : Shp := .join 8 2153 s14 s14
theorem s15_ok : Priced s15 0xfc00000000000001525e80000000000000000040 :=
 join s14_ok s14_ok fee_s1_2 rfl rfl (by decide) (by decide) (by decide)
def s16 : Shp := .join 9 8194 s15 s15
theorem s16_ok : Priced s16 0x1fc00000000000007106e10000000000000000080 :=
 join s15_ok s15_ok fee_s1_1 rfl rfl (by decide) (by decide) (by decide)
def s17 : Shp := .join 0 56 s0 s0
theorem s17_ok : Priced s17 0x400000000000000000001 :=
 join s0_ok s0_ok fee_s1_z56 rfl rfl (by decide) (by decide) (by decide)
def s18 : Shp := .join 3 114 s17 s17
theorem s18_ok : Priced s18 0x40000000000000000cc00000000000000000002 :=
 join s17_ok s17_ok fee_s1_6 rfl rfl (by decide) (by decide) (by decide)
def s19 : Shp := .join 5 199 s18 s18
theorem s19_ok : Priced s19 0xc0000000000000004c440000000000000000004 :=
 join s18_ok s18_ok fee_s1_5 rfl rfl (by decide) (by decide) (by decide)
def s20 : Shp := .join 6 380 s19 s19
theorem s20_ok : Priced s20 0x1c00000000000000133390000000000000000008 :=
 join s19_ok s19_ok fee_s1_4 rfl rfl (by decide) (by decide) (by decide)
def s21 : Shp := .join 7 818 s13 s20
theorem s21_ok : Priced s21 0x5c000000000000005094a0000000000000000018 :=
 join s13_ok s20_ok fee_s1_3 rfl rfl (by decide) (by decide) (by decide)
def s22 : Shp := .join 8 2153 s14 s21
theorem s22_ok : Priced s22 0xdc000000000000014b7200000000000000000038 :=
 join s14_ok s21_ok fee_s1_2 rfl rfl (by decide) (by decide) (by decide)
def s23 : Shp := .join 9 8194 s15 s22
theorem s23_ok : Priced s23 0x1dc00000000000007098190000000000000000078 :=
 join s15_ok s22_ok fee_s1_1 rfl rfl (by decide) (by decide) (by decide)
def s24 : Shp := .join 6 1037500 s16 s23
theorem s24_ok : Priced s24 0x3dc0000000000004e21efe00000000000000000f8 :=
 join s16_ok s23_ok fee_s1_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_1 : shape (Frozen.htShape 1)=s24:=by rfl
theorem price_1 : Priced (shape (Frozen.htShape 1)) 0x3dc0000000000004e21efe00000000000000000f8:=by
 rw [exact_1]
 exact s24_ok
theorem ideal_1 : fail (Frozen.htShape 1) ≤ 1/2^38 :=
 bound price_1 (by norm_num)
def s68 : Shp := .tip 9
theorem s68_ok : Priced s68 0:=leaf 9
def s25 : Shp := .join 0 74 s68 s68
theorem s25_ok : Priced s25 0x510000000000000000001 :=
 join s68_ok s68_ok fee_s2_z74 rfl rfl (by decide) (by decide) (by decide)
def s26 : Shp := .join 4 117 s25 s25
theorem s26_ok : Priced s26 0x20000000000000016060000000000000000002 :=
 join s25_ok s25_ok fee_s2_6 rfl rfl (by decide) (by decide) (by decide)
def s27 : Shp := .join 5 202 s26 s26
theorem s27_ok : Priced s27 0x60000000000000061850000000000000000004 :=
 join s26_ok s26_ok fee_s2_5 rfl rfl (by decide) (by decide) (by decide)
def s28 : Shp := .join 6 379 s27 s27
theorem s28_ok : Priced s28 0xe00000000000001626e0000000000000000008 :=
 join s27_ok s27_ok fee_s2_4 rfl rfl (by decide) (by decide) (by decide)
def s29 : Shp := .join 7 797 s28 s28
theorem s29_ok : Priced s29 0x1e00000000000004f5f50000000000000000010 :=
 join s28_ok s28_ok fee_s2_3 rfl rfl (by decide) (by decide) (by decide)
def s30 : Shp := .join 8 2008 s29 s29
theorem s30_ok : Priced s30 0x3e000000000000139d330000000000000000020 :=
 join s29_ok s29_ok fee_s2_2 rfl rfl (by decide) (by decide) (by decide)
def s31 : Shp := .join 9 7044 s30 s30
theorem s31_ok : Priced s31 0x7e00000000000064c0a60000000000000000040 :=
 join s30_ok s30_ok fee_s2_1 rfl rfl (by decide) (by decide) (by decide)
def s32 : Shp := .join 5 1533400 s31 s31
theorem s32_ok : Priced s32 0xfe000000000003be9d5c0000000000000000080 :=
 join s31_ok s31_ok fee_s2_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_2 : shape (Frozen.htShape 2)=s32:=by rfl
theorem price_2 : Priced (shape (Frozen.htShape 2)) 0xfe000000000003be9d5c0000000000000000080:=by
 rw [exact_2]
 exact s32_ok
theorem ideal_2 : fail (Frozen.htShape 2) ≤ 1/2^44 :=
 bound price_2 (by norm_num)
def s33 : Shp := .tip 12
theorem s33_ok : Priced s33 0:=leaf 12
def s34 : Shp := .join 0 112 s33 s33
theorem s34_ok : Priced s34 0x900000000000000000001 :=
 join s33_ok s33_ok fee_s3_z112 rfl rfl (by decide) (by decide) (by decide)
def s35 : Shp := .join 4 115 s34 s34
theorem s35_ok : Priced s35 0x32200001000000000000002 :=
 join s34_ok s34_ok fee_s3_6 rfl rfl (by decide) (by decide) (by decide)
def s36 : Shp := .join 4 134 s35 s35
theorem s36_ok : Priced s36 0x97e90003000000000000004 :=
 join s35_ok s35_ok fee_s3_5 rfl rfl (by decide) (by decide) (by decide)
def s37 : Shp := .join 4 274 s36 s36
theorem s37_ok : Priced s37 0x175f60007000000000000008 :=
 join s36_ok s36_ok fee_s3_4 rfl rfl (by decide) (by decide) (by decide)
def s38 : Shp := .join 6 543 s37 s37
theorem s38_ok : Priced s38 0x41130000f000000000000010 :=
 join s37_ok s37_ok fee_s3_3 rfl rfl (by decide) (by decide) (by decide)
def s39 : Shp := .join 7 1492 s38 s38
theorem s39_ok : Priced s39 0xca221001f000000000000020 :=
 join s38_ok s38_ok fee_s3_2 rfl rfl (by decide) (by decide) (by decide)
def s40 : Shp := .join 8 7183 s39 s39
theorem s40_ok : Priced s40 0x3b3bd2003f000000000000040 :=
 join s39_ok s39_ok fee_s3_1 rfl rfl (by decide) (by decide) (by decide)
def s41 : Shp := .join 0 115 s33 s33
theorem s41_ok : Priced s41 0x900000000000000000001 :=
 join s33_ok s33_ok fee_s3_z115 rfl rfl (by decide) (by decide) (by decide)
def s42 : Shp := .join 4 134 s35 s41
theorem s42_ok : Priced s42 0x66590002000000000000003 :=
 join s35_ok s41_ok fee_s3_5 rfl rfl (by decide) (by decide) (by decide)
def s43 : Shp := .join 4 274 s36 s42
theorem s43_ok : Priced s43 0x144660006000000000000007 :=
 join s36_ok s42_ok fee_s3_4 rfl rfl (by decide) (by decide) (by decide)
def s44 : Shp := .join 6 543 s37 s43
theorem s44_ok : Priced s44 0x3dfa0000e00000000000000f :=
 join s37_ok s43_ok fee_s3_3 rfl rfl (by decide) (by decide) (by decide)
def s45 : Shp := .join 4 134 s41 s41
theorem s45_ok : Priced s45 0x34c90001000000000000002 :=
 join s41_ok s41_ok fee_s3_5 rfl rfl (by decide) (by decide) (by decide)
def s46 : Shp := .join 4 274 s45 s45
theorem s46_ok : Priced s46 0xafb60003000000000000004 :=
 join s45_ok s45_ok fee_s3_4 rfl rfl (by decide) (by decide) (by decide)
def s47 : Shp := .join 6 543 s46 s46
theorem s47_ok : Priced s47 0x284b00007000000000000008 :=
 join s46_ok s46_ok fee_s3_3 rfl rfl (by decide) (by decide) (by decide)
def s48 : Shp := .join 7 1492 s44 s47
theorem s48_ok : Priced s48 0xae4110016000000000000017 :=
 join s44_ok s47_ok fee_s3_2 rfl rfl (by decide) (by decide) (by decide)
def s49 : Shp := .join 7 1492 s47 s47
theorem s49_ok : Priced s49 0x98921000f000000000000010 :=
 join s47_ok s47_ok fee_s3_2 rfl rfl (by decide) (by decide) (by decide)
def s50 : Shp := .join 8 7183 s48 s49
theorem s50_ok : Priced s50 0x3664c20026000000000000027 :=
 join s48_ok s49_ok fee_s3_1 rfl rfl (by decide) (by decide) (by decide)
def s51 : Shp := .join 19 1 s40 s50
theorem s51_ok : Priced s51 0x384e9750066000000000000067 :=
 join s40_ok s50_ok fee_s3_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_3 : shape (Frozen.htShape 3)=s51:=by rfl
theorem price_3 : Priced (shape (Frozen.htShape 3)) 0x384e9750066000000000000067:=by
 rw [exact_3]
 exact s51_ok
def s52 : Shp := .tip 28
theorem s52_ok : Priced s52 0:=leaf 28
def s53 : Shp := .join 0 775 s52 s52
theorem s53_ok : Priced s53 0x3100000000000000000001 :=
 join s52_ok s52_ok fee_s4_z775 rfl rfl (by decide) (by decide) (by decide)
def s54 : Shp := .join 8 1953 s53 s53
theorem s54_ok : Priced s54 0x100000000000000000930510000000000000000002 :=
 join s53_ok s53_ok fee_s4_2 rfl rfl (by decide) (by decide) (by decide)
def s55 : Shp := .join 9 6752 s54 s54
theorem s55_ok : Priced s55 0x300000000000000004c93e30000000000000000004 :=
 join s54_ok s54_ok fee_s4_1 rfl rfl (by decide) (by decide) (by decide)
def s56 : Shp := .join 6 704100 s55 s55
theorem s56_ok : Priced s56 0xe000000000000000350cbc60000000000000000008 :=
 join s55_ok s55_ok fee_s4_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_4 : shape (Frozen.ownerShape 4)=s56:=by rfl
theorem price_4 : Priced (shape (Frozen.ownerShape 4)) 0xe000000000000000350cbc60000000000000000008:=by
 rw [exact_4]
 exact s56_ok
theorem ideal_4 : fail (Frozen.ownerShape 4) ≤ 1/2^32 :=
 bound price_4 (by norm_num)
def s57 : Shp := .join 0 136 s52 s52
theorem s57_ok : Priced s57 0x3100000000000000000001 :=
 join s52_ok s52_ok fee_s4_z136 rfl rfl (by decide) (by decide) (by decide)
def s58 : Shp := .join 4 775 s57 s57
theorem s58_ok : Priced s58 0x10000000000000000004e600000000000000000002 :=
 join s57_ok s57_ok fee_s4_3 rfl rfl (by decide) (by decide) (by decide)
def s59 : Shp := .join 8 1953 s58 s58
theorem s59_ok : Priced s59 0x3000000000000000009c6f10000000000000000004 :=
 join s58_ok s58_ok fee_s4_2 rfl rfl (by decide) (by decide) (by decide)
def s60 : Shp := .join 9 6752 s59 s59
theorem s60_ok : Priced s60 0x700000000000000004dc1230000000000000000008 :=
 join s59_ok s59_ok fee_s4_1 rfl rfl (by decide) (by decide) (by decide)
def s61 : Shp := .join 6 704100 s60 s60
theorem s61_ok : Priced s61 0x1600000000000000035326460000000000000000010 :=
 join s60_ok s60_ok fee_s4_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_5 : shape (Frozen.ownerShape 5)=s61:=by rfl
theorem price_5 : Priced (shape (Frozen.ownerShape 5)) 0x1600000000000000035326460000000000000000010:=by
 rw [exact_5]
 exact s61_ok
theorem ideal_5 : fail (Frozen.ownerShape 5) ≤ 1/2^31 :=
 bound price_5 (by norm_num)
def s62 : Shp := .join 0 71 s52 s52
theorem s62_ok : Priced s62 0x3100000000000000000001 :=
 join s52_ok s52_ok fee_s4_z71 rfl rfl (by decide) (by decide) (by decide)
def s63 : Shp := .join 4 136 s62 s62
theorem s63_ok : Priced s63 0x100000000000000000019d10000000000000000002 :=
 join s62_ok s62_ok fee_s4_4 rfl rfl (by decide) (by decide) (by decide)
def s64 : Shp := .join 4 775 s63 s63
theorem s64_ok : Priced s64 0x30000000000000000007be20000000000000000004 :=
 join s63_ok s63_ok fee_s4_3 rfl rfl (by decide) (by decide) (by decide)
def s65 : Shp := .join 8 1953 s64 s64
theorem s65_ok : Priced s65 0x700000000000000000a21f50000000000000000008 :=
 join s64_ok s64_ok fee_s4_2 rfl rfl (by decide) (by decide) (by decide)
def s66 : Shp := .join 9 6752 s65 s65
theorem s66_ok : Priced s66 0xf00000000000000004e772b0000000000000000010 :=
 join s65_ok s65_ok fee_s4_1 rfl rfl (by decide) (by decide) (by decide)
def s67 : Shp := .join 6 704100 s66 s66
theorem s67_ok : Priced s67 0x2600000000000000035492560000000000000000020 :=
 join s66_ok s66_ok fee_s4_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_6 : shape (Frozen.ownerShape 6)=s67:=by rfl
theorem price_6 : Priced (shape (Frozen.ownerShape 6)) 0x2600000000000000035492560000000000000000020:=by
 rw [exact_6]
 exact s67_ok
theorem ideal_6 : fail (Frozen.ownerShape 6) ≤ 1/2^30 :=
 bound price_6 (by norm_num)
end A156.Virtual
end
end
section
noncomputable section
namespace A156.Virtual
open A156.Flow A156.Sampling A156.Window
open ShrincsGolfCandidate.Match Finset
open ShrincsGolfCandidate.Match.Shp (Orc)
def addend (m : ℕ):=(4*m)^2 * 2^126 + (4*m)^4
def excess : Shp→ ℕ
 | .tip _=>0
 | .join _ _ l r=>excess l + excess r + addend l.cap
theorem enlarged (b m n : ℕ) :
  ((4*m : ℕ) : ℝ)^2 * (1/2^126 * pE b m n) +
   ((4*m : ℕ) : ℝ)^4 * (1/2^126)^2 ≤ (addend m : ℝ) / 2^252:=by
 have ne : Nonempty (Fin (2^b)):=⟨⟨0,by positivity⟩⟩
 have h : pE b m n ≤ 1 :=
  max_le (pr_le_one _) (max_le (pr_le_one _) (pr_le_one _))
 calc
  _ ≤ ((4*m : ℕ) : ℝ)^2 * (1/2^126 * 1) +
     ((4*m : ℕ) : ℝ)^4 * (1/2^126)^2:=by gcongr
  _=_:=by unfold addend; push_cast; ring
theorem total : ∀ s : Shp,
  errClean s + errF (1/2^126) s ≤ errG (1/2^126) s + (excess s : ℝ)/2^252
 | .tip _=>by simp [errClean,errF,errG,excess]
 | .join b n l r=>by
  rw [errClean,errF,errG,excess,Nat.cast_add,Nat.cast_add,add_div,add_div]
  linarith only [total l,total r,enlarged b l.cap n]
theorem ready_bound (A : Scan (project 120) residue)
  {s : Shp} {u : ℕ} (p : Priced s u) :
  pr (fun o : Orc Node Answer s => ¬ Ready A s o) ≤
   (u : ℝ)/2^200 + (excess s : ℝ)/2^252:=by
 refine (pr_mono (Q:=fun o => ¬ CleanLists s o ∨ ¬ Fulln A s o)
  (fun o h=>by unfold Ready at h; tauto)).trans ?_
 refine (pr_or _ _).trans ?_
 exact (add_le_add (clean_fail _ p.1)
  (full_fail A _ share_merkle s p.1 p.2.1)).trans
   ((total s).trans (add_le_add_left p.2.2 _))
theorem ready_dyadic (A : Scan (project 120) residue)
  {s : Shp} {u d k : ℕ} (p : Priced s u) (amount : excess s=d)
  (ok : (u : ℝ)/2^200 + (d : ℝ)/2^252 ≤ 1/2^k) :
  pr (fun o : Orc Node Answer s => ¬ Ready A s o) ≤ 1/2^k:=by
 refine (ready_bound A p).trans ?_
 rw [amount]
 exact ok
end A156.Virtual
end
end
section
set_option Elab.async false
noncomputable section
namespace A156.Virtual
open A156.Flow A156.Sampling A156.Window
open ShrincsGolfCandidate.Match
theorem excess_0 : excess (shape (Frozen.htShape 0))=0x12dfc8c400000000000000000f461cf303482900:=by
 rw [exact_0]
 decide +kernel
theorem joint_0 (A : Scan (project 120) residue) :
  pr (fun o : Shp.Orc Node Answer (shape (Frozen.htShape 0)) => ¬ Ready A (shape (Frozen.htShape 0)) o) ≤ 1/2^33 :=
 ready_dyadic A price_0 excess_0 (by norm_num)
theorem excess_1 : excess (shape (Frozen.htShape 1))=0x13887bf80000000000000000102ce57319639a00:=by
 rw [exact_1]
 decide +kernel
theorem joint_1 (A : Scan (project 120) residue) :
  pr (fun o : Shp.Orc Node Answer (shape (Frozen.htShape 1)) => ¬ Ready A (shape (Frozen.htShape 1)) o) ≤ 1/2^38 :=
 ready_dyadic A price_1 excess_1 (by norm_num)
theorem excess_2 : excess (shape (Frozen.htShape 2))=0xefa7570000000000000000008de57bd474b6c00:=by
 rw [exact_2]
 decide +kernel
theorem joint_2 (A : Scan (project 120) residue) :
  pr (fun o : Shp.Orc Node Answer (shape (Frozen.htShape 2)) => ¬ Ready A (shape (Frozen.htShape 2)) o) ≤ 1/2^44 :=
 ready_dyadic A price_2 excess_2 (by norm_num)
theorem excess_4 : excess (shape (Frozen.ownerShape 4))=0xd432f180000000000000000077e1262616a8600:=by
 rw [exact_4]
 decide +kernel
theorem joint_4 (A : Scan (project 120) residue) :
  pr (fun o : Shp.Orc Node Answer (shape (Frozen.ownerShape 4)) => ¬ Ready A (shape (Frozen.ownerShape 4)) o) ≤ 1/2^32 :=
 ready_dyadic A price_4 excess_4 (by norm_num)
theorem excess_5 : excess (shape (Frozen.ownerShape 5))=0xd4c99180000000000000000077e1305ccf28600:=by
 rw [exact_5]
 decide +kernel
theorem joint_5 (A : Scan (project 120) residue) :
  pr (fun o : Shp.Orc Node Answer (shape (Frozen.ownerShape 5)) => ¬ Ready A (shape (Frozen.ownerShape 5)) o) ≤ 1/2^31 :=
 ready_dyadic A price_5 excess_5 (by norm_num)
theorem excess_6 : excess (shape (Frozen.ownerShape 6))=0xd5249580000000000000000077e131e9f089600:=by
 rw [exact_6]
 decide +kernel
theorem joint_6 (A : Scan (project 120) residue) :
  pr (fun o : Shp.Orc Node Answer (shape (Frozen.ownerShape 6)) => ¬ Ready A (shape (Frozen.ownerShape 6)) o) ≤ 1/2^30 :=
 ready_dyadic A price_6 excess_6 (by norm_num)
end A156.Virtual
end
end
section
open Finset BigOperators
namespace ShrincsGolfCandidate.Match
open Shp
noncomputable def geo (x : ℝ) : ℕ → (ℕ → ℝ)→ ℝ
 | 0,F=>F 0
 | C + 1,F=>x * F 1 + (1 - x) * geo x C fun m=>F (m + 1)
theorem geo_mono {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ∀ (C : ℕ) {F G : ℕ → ℝ},(∀ m ≤ C,F m ≤ G m)→ geo x C F ≤ geo x C G
  | 0,_,_,h=>h 0 le_rfl
  | C + 1, _, _, h => add_le_add (mul_le_mul_of_nonneg_left (h 1 (by omega)) h0)
      (mul_le_mul_of_nonneg_left (geo_mono h0 h1 C fun m hm=>h (m + 1) (by omega)) (by linarith))
theorem geo_lin {ι : Type*} (x a : ℝ) (S : Finset ι) (d : ι → ℝ) : ∀ (C : ℕ) (p : ι → ℕ → ℝ),
    geo x C (fun m=>a + ∑ s ∈ S,p s m * d s)=a + ∑ s ∈ S,geo x C (p s) * d s
  | 0,_=>rfl
  | C + 1,p=>by
    simp only [geo]
    rw [geo_lin x a S d C fun s m=>p s (m + 1)]
    simp only [add_mul,sum_add_distrib,mul_add,mul_sum,mul_assoc]
    ring
theorem geo_ex {Ω : Type*} [Fintype Ω] (x : ℝ) : ∀ (C : ℕ) (F : Ω → ℕ → ℝ),𝔼 o,geo x C (F o)=geo x C fun m => 𝔼 o,F o m
  | 0,_=>rfl
  | C + 1,F=>by
    simp only [geo]
    rw [expect_add_distrib,← mul_expect,← mul_expect,geo_ex x C fun o m=>F o (m + 1)]
theorem geo_smul (x c : ℝ) : ∀ (C : ℕ) (F : ℕ → ℝ),geo x C (fun m=>c * F m)=c * geo x C F
 | 0,_=>rfl
 | C + 1,F=>by simp only [geo]; rw [geo_smul x c C fun m=>F (m + 1)]; ring
theorem geo_zero (x : ℝ) : ∀ C : ℕ,geo x C (fun _=>0)=0
 | 0=>rfl
 | C + 1=>by simp [geo,geo_zero x C]
theorem geo_tilt {x z y : ℝ} (hx : x ≤ 1) (hz : 1 ≤ z) (hy : y=1 - (1 - x) * z) (y0 : 0 < y) : ∀ (C : ℕ) (F : ℕ → ℝ),(∀ m,0 ≤ F m)→
    geo x C (fun m=>z ^ m * F m) ≤ x * z / y * geo y C F
  | 0,F,h=>by
    have : 1 ≤ x * z / y:=by rw [le_div_iff₀ y0]; nlinarith
    simpa [geo] using le_mul_of_one_le_left (h 0) this
  | C + 1,F,h=>by
    have ih:=geo_tilt hx hz hy y0 C (fun m=>F (m + 1)) fun m=>h _
    have e : (fun m=>z ^ (m + 1) * F (m + 1))=fun m=>z * (z ^ m * F (m + 1)):=funext fun m=>by ring
    simp only [geo]
    rw [e,geo_smul]
    have e2 : (1 - x) * z=1 - y:=by linarith
    have e3 : x * z / y * (y * F 1)=x * z * F 1:=by field_simp
    have h1 : 0 ≤ (1 - x) * z:=mul_nonneg (by linarith) (by linarith)
    calc x * (z ^ 1 * F 1) + (1 - x) * (z * geo x C fun m => z ^ m * F (m + 1))
        = x * z * F 1 + (1 - x) * z * geo x C fun m=>z ^ m * F (m + 1):=by ring
      _ ≤ x * z * F 1 + (1 - x) * z * (x * z / y * geo y C fun m=>F (m + 1)):=by gcongr
      _=_:=by rw [mul_add,e3,e2]; ring
theorem tries_congr {ι V : Type*} (A : V→ Bool) {f g : ι → V} : ∀ {I : List ι},(∀ i ∈ I,f i=g i)→ tries A f I=tries A g I
  | [],_=>rfl
  | i :: I,h=>by rw [tries,tries,h i (by simp),tries_congr A fun j hj=>h j (by simp [hj])]
section
variable {V ι : Type} [Fintype V] [Nonempty V] [Fintype ι] [DecidableEq ι]
theorem ex_coord (i : ι) (φ : V→ ℝ) (H : (ι → V)→ ℝ) (hH : ∀ f v,H (Function.update f i v)=H f) : 𝔼 f,φ (f i) * H f=(𝔼 v,φ v) * 𝔼 f,H f:=by
 obtain ⟨v0⟩ := ‹Nonempty V›
 set e:=(Equiv.funSplitAt i V).symm
 have e1 : ∀ p,e p i=p.1:=fun p=>by simp [e,Equiv.funSplitAt,Equiv.piSplitAt]
 have e2 : ∀ p,H (e p)=H (e (v0,p.2)):=fun p=>by
   rw [← hH (e p) v0]
   congr 1
   funext j
   by_cases h : j=i
   · subst h; simp [e1]
   · simp [e,Equiv.funSplitAt,Equiv.piSplitAt,h]
 rw [← ex_equiv e,← ex_equiv e H,ex_prod,ex_prod]
 simp only [e1]
 have : ∀ v,𝔼 g,H (e (v,g)) = 𝔼 g,H (e (v0,g)):=fun v=>expect_congr rfl fun g _=>e2 (v,g)
 simp only [this,← mul_expect,← expect_mul,Fintype.expect_const]
theorem ex_tries (A : V→ Bool) {x : ℝ} (hx : (𝔼 v,if A v then (1 : ℝ) else 0)=x) : ∀ (I : List ι),I.Nodup→ ∀ F : ℕ → ℝ,𝔼 f : ι → V,F (tries A f I)=geo x I.length F
  | [],_,F=>by simp only [tries,geo,List.length_nil,Fintype.expect_const]
  | i :: I,h,F=>by
    obtain ⟨hi,hI⟩:=List.nodup_cons.1 h
    have hc : ∀ f v,F (tries A (Function.update f i v) I + 1)=F (tries A f I + 1):=fun f v=>by
      rw [tries_congr A (f:=Function.update f i v) (g:=f) fun j hj=>Function.update_of_ne (fun e : j=i=>hi (e ▸ hj)) v f]
    have e : ∀ f : ι → V,F (tries A f (i :: I))=(if A (f i) then (1 : ℝ) else 0) * F 1 + (1 - if A (f i) then (1 : ℝ) else 0) * F (tries A f I + 1):=fun f=>by
      rw [tries]; split_ifs <;> simp
    rw [expect_congr rfl fun f _=>e f,expect_add_distrib,ex_coord i (fun v=>if A v then (1 : ℝ) else 0) (fun _=>F 1) fun _ _=>rfl,
      ex_coord i (fun v=>1 - if A v then (1 : ℝ) else 0) _ hc,expect_sub_distrib,hx,Fintype.expect_const,Fintype.expect_const,ex_tries A hx I hI fun m=>F (m + 1)]
    rfl
end
section
variable {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V] (π : V→ N) (res : ∀ b,N→ Fin (2 ^ b)) (A : V→ Bool)
theorem MoU_eq [Nonempty V] {x : ℝ} (hx : (𝔼 v,if A v then (1 : ℝ) else 0)=x) (z : ℝ) (s : Shp) :
    MoU π res A z s=geo x s.cap fun m=>z ^ m * Mo π res z s m:=by
  classical
  have e : ∀ o : Orc N V s,(𝔼 f : Inp N s→ V,if Goodn π res s o then z ^ lzyU π res A s (o,f) else 0) =
      geo x s.cap fun m=>z ^ m * if Goodn π res s o then z ^ lzy π res s m o else 0:=fun o=>by
    by_cases h : Goodn π res s o
    · simp only [h,if_true,lzyU]
      rw [ex_tries A hx _ h.nodup fun m=>z ^ (m + lzy π res s m o),h.len]
      simp only [pow_add]
    · simp only [h,if_false,mul_zero,geo_zero,Fintype.expect_const]
  rw [MoU,ex_prod,expect_congr rfl fun o _=>e o,geo_ex]
  simp only [← mul_expect,Mo]
noncomputable def sv (R : Type*) [Fintype R] [DecidableEq R] (y : ℝ) (n m : ℕ) : ℝ := 𝔼 p : (Fin n→ R) × (Fin m→ R),(1 - y) ^ cnt p.1 p.2
theorem geo_ind {y : ℝ} (h1 : y ≤ 1) : ∀ C k : ℕ,geo y C (fun T=>if k < T then 1 else 0) ≤ (1 - y) ^ k
  | 0,k=>by simpa [geo] using pow_nonneg (by linarith) k
  | C + 1,0=>by
    have : ∀ C,geo y C (fun _=>1)=1:=fun C=>by
      induction C with
      | zero=>rfl
      | succ C ih=>simp only [geo,ih]; ring
    simp [geo,this]
  | C + 1,k + 1=>by
    have:=mul_le_mul_of_nonneg_left (geo_ind h1 C k) (by linarith : 0 ≤ 1 - y)
    simpa [geo,pow_succ'] using this
theorem geo_pT {R : Type*} [Fintype R] [DecidableEq R] {y : ℝ} (h1 : y ≤ 1) (n m C : ℕ) : geo y C (pT R n m) ≤ sv R y n m:=by
  classical
  have e : geo y C (pT R n m) = 𝔼 p : (Fin n→ R) × (Fin m→ R),geo y C fun T=>if cnt p.1 p.2 < T then 1 else 0:=by
    rw [geo_ex]; congr 1; funext T; exact expect_congr rfl fun p _=>by congr
  rw [e]
  exact ex_le_ex fun p=>geo_ind h1 C _
theorem sv_le {R : Type} [Fintype R] [DecidableEq R] [Nonempty R] {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) (n m : ℕ) (hm : 0 < m) {r : ℝ} (hr : r=Fintype.card R) :
    sv R y n m ≤ Real.exp (-(y * n * m / r)) * (1 + (Real.exp (y ^ 2 * n / (2 * r) * m ^ 2) - 1) / m ^ 2 * (m + m * (m - 1) / r)):=by
  classical
  have r0 : 0 < r:=by rw [hr]; exact_mod_cast Fintype.card_pos
  have m0 : (0 : ℝ) < m:=by exact_mod_cast hm
  set lam:=y ^ 2 * n / (2 * r)
  have lam0 : 0 ≤ lam:=by positivity
  let d : (Fin m→ R)→ R→ ℕ := fun g a => #{j | g j=a}
  let S : (Fin m→ R)→ ℝ := fun g => ∑ a,(d g a : ℝ) ^ 2
  have d1 : ∀ g,∑ a,(d g a : ℝ)=m:=fun g=>by
    have:=card_eq_sum_card_fiberwise (f:=g) (s:=univ) (t:=univ) fun _ _=>mem_univ _
    rw [card_univ,Fintype.card_fin] at this
    exact_mod_cast this.symm
  have S0 : ∀ g,0 ≤ S g:=fun g=>sum_nonneg fun _ _=>by positivity
  have S1 : ∀ g,S g ≤ m ^ 2:=fun g=>by
    rw [← d1 g]; exact sum_sq_le_sq_sum_of_nonneg fun _ _=>Nat.cast_nonneg _
  have left : ∀ g : Fin m→ R,𝔼 f : Fin n→ R,(1 - y) ^ cnt f g ≤ Real.exp (-(y * n * m / r)) * Real.exp (lam * S g):=fun g=>by
    have e1 : ∀ f : Fin n→ R,(1 - y) ^ cnt f g = ∏ i,(1 - y) ^ d g (f i):=fun f=>by
      rw [prod_pow_eq_pow_sum]
      congr 1
      rw [cnt,card_filter,← univ_product_univ,sum_product]
      exact sum_congr rfl fun i _=>by
        change _ = #{j | g j=f i}
        rw [card_filter]; exact sum_congr rfl fun j _=>by simp only [eq_comm]
    have e2 : 𝔼 f : Fin n→ R,(1 - y) ^ cnt f g=(𝔼 a,(1 - y) ^ d g a) ^ n:=by
      rw [expect_congr rfl fun f _=>e1 f,Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,div_pow,Fintype.sum_pow]
      simp
    have e3 : 𝔼 a,(1 - y) ^ d g a ≤ Real.exp (-(y * m / r) + y ^ 2 * S g / (2 * r)):=by
      refine (ex_le_ex fun a=>Cost.bonf y h0 h1 (d g a)).trans (le_trans (le_of_eq ?_) (Real.add_one_le_exp _))
      rw [Fintype.expect_eq_sum_div_card,← hr,sum_add_distrib,sum_sub_distrib,← sum_mul,d1,← sum_div,← sum_mul]
      simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,← hr]
      field_simp
      ring
    rw [e2,← Real.exp_add]
    refine (pow_le_pow_left₀ (expect_nonneg fun a _=>pow_nonneg (by linarith) _) e3 n).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]
    congr 1
    simp only [lam]
    ring
  have chord : ∀ g,Real.exp (lam * S g) ≤ 1 + (Real.exp (lam * m ^ 2) - 1) / m ^ 2 * S g:=fun g=>by
    have t0 : 0 ≤ S g / m ^ 2:=div_nonneg (S0 g) (by positivity)
    have t1 : S g / m ^ 2 ≤ 1:=(div_le_one (by positivity)).2 (S1 g)
    have:=convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (lam * m ^ 2)) (sub_nonneg.2 t1) t0 (by ring)
    simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at this
    rw [show S g / m ^ 2 * (lam * m ^ 2)=lam * S g by field_simp] at this
    refine this.trans (le_of_eq ?_)
    ring
  have mean : 𝔼 g,S g=m + m * (m - 1) / r:=by
    have a1 : ∀ g,S g = ∑ i : Fin m,∑ j : Fin m,if g i=g j then (1 : ℝ) else 0:=fun g=>by
      have : ∀ a,(d g a : ℝ) ^ 2 = ∑ i : Fin m,∑ j : Fin m,if g i=a∧g j=a then (1 : ℝ) else 0:=fun a=>by
        simp only [d,card_filter]
        push_cast
        rw [sq,sum_mul_sum]
        exact sum_congr rfl fun i _=>sum_congr rfl fun j _=>by split_ifs <;> simp_all
      simp only [S,this]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_eq_single (g i)]
      · simp only [true_and,eq_comm]
      · intro a _ ha; rw [if_neg fun h=>ha h.1.symm]
      · simp
    have a2 : ∀ i j : Fin m,(𝔼 g : Fin m→ R,if g i=g j then (1 : ℝ) else 0)=if i=j then 1 else 1 / r:=fun i j=>by
      by_cases h : i=j
      · simp [h]
      rw [if_neg h]
      have he : Function.Injective ![i,j]:=by
        intro a b; fin_cases a <;> fin_cases b <;> simp [h,Ne.symm h]
      refine Eq.trans (expect_congr rfl fun g _ => ?_) ((ex_pull (V:=R) (R:=R) id (fun a=>by simp [filter_eq']) ![i,j] he fun f=>if f 0=f 1 then (1 : ℝ) else 0).trans ?_)
      · rfl
      rw [← ex_equiv (finTwoArrowEquiv R).symm,ex_prod]
      have : ∀ a : R,(𝔼 b : R,if (finTwoArrowEquiv R).symm (a,b) 0=(finTwoArrowEquiv R).symm (a,b) 1 then (1 : ℝ) else 0)=1 / r:=fun a=>by
        simp [finTwoArrowEquiv,Fintype.expect_eq_sum_div_card,hr]
      simp only [this,Fintype.expect_const]
    simp only [a1]
    rw [expect_sum_comm]
    simp only [expect_sum_comm,a2]
    have : ∀ i : Fin m,(∑ j : Fin m,if i=j then (1 : ℝ) else 1 / r)=1 + (m - 1) / r:=fun i=>by
      rw [← add_sum_erase _ _ (mem_univ i),if_pos rfl,sum_congr rfl fun j hj=>if_neg (ne_of_mem_erase hj).symm,sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_sub hm]
      push_cast; ring
    simp only [this,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have c0 : 0 ≤ (Real.exp (lam * m ^ 2) - 1) / m ^ 2:=div_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity))) (by positivity)
  rw [sv,ex_prod,expect_comm]
  refine (ex_le_ex fun g=>(left g).trans (mul_le_mul_of_nonneg_left (chord g) (Real.exp_pos _).le)).trans (le_of_eq ?_)
  rw [← mul_expect,expect_add_distrib,← mul_expect,mean,Fintype.expect_const]
theorem MoU_le [Nonempty V] {x z y : ℝ} (hx : (𝔼 v,if A v then (1 : ℝ) else 0)=x) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hz : 1 ≤ z) (hy : y=1 - (1 - x) * z) (y0 : 0 < y) (b C : ℕ) (l r : Shp)
    (hb : Bal fun v=>res b (π v)) (hc : l.cap=r.cap) (Al Ar : ℕ → ℝ) (hA : ∀ j ≤ l.cap,Mo π res z l j ≤ Al j) (hB : ∀ j ≤ l.cap,Mo π res z r j ≤ Ar j) (q : ℕ → ℝ)
    (hq : ∀ s < l.cap + l.cap,sv (Fin (2 ^ b)) y ((s + 1) / 2) (s / 2) ≤ q s)
    (hG : ∀ s < l.cap + l.cap,z ^ s * (Al ((s + 1) / 2) * Ar (s / 2)) ≤ z ^ (s + 1) * (Al ((s + 1 + 1) / 2) * Ar ((s + 1) / 2))) :
    MoU π res A z (join b C l r) ≤ x * z / y * (Al 0 * Ar 0 + ∑ s ∈ range (l.cap + l.cap),q s *
      (z ^ (s + 1) * (Al ((s + 1 + 1) / 2) * Ar ((s + 1) / 2)) - z ^ s * (Al ((s + 1) / 2) * Ar (s / 2)))):=by
  classical
  have y1 : y ≤ 1:=by rw [hy]; nlinarith
  rw [MoU_eq π res A hx]
  refine (geo_tilt hx1 hz hy y0 _ _ fun m=>expect_nonneg fun o _=>by split_ifs <;> positivity).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (geo_mono y0.le y1 _ fun m _=>Mo_join π res z hz b C m l r hb hc Al Ar hA hB (fun s=>pT (Fin (2 ^ b)) ((s + 1) / 2) (s / 2) m) (fun _ _=>le_rfl) hG).trans ?_
  rw [geo_lin y _ _ _ _ fun s m=>pT (Fin (2 ^ b)) ((s + 1) / 2) (s / 2) m]
  refine add_le_add_right (sum_le_sum fun s hs=>mul_le_mul_of_nonneg_right ((geo_pT y1 _ _ _).trans (hq s (mem_range.1 hs))) (sub_nonneg.2 (hG s (mem_range.1 hs)))) _
end
end ShrincsGolfCandidate.Match
open Finset BigOperators
namespace ShrincsGolfCandidate.Match
open Shp Cost
section
variable {V N : Type} [Fintype V] [DecidableEq V] [Fintype N] [DecidableEq N] {π : V→ N} {res : ∀ b,N→ Fin (2 ^ b)} {Acc : V→ Bool}
theorem MoU_tab [Nonempty V] {x z y M : ℝ} (hx : (𝔼 v,if Acc v then (1 : ℝ) else 0)=x) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hz : 1 ≤ z) (hy : y=1 - (1 - x) * z) (y0 : 0 < y) {b C : ℕ}
    {l r : Shp} (hb : Bal fun v=>res b (π v)) (hc : l.cap=r.cap) {A B : List ℕ} (mA : Mon A) (mB : Mon B) (lA : l.cap < A.length) (lB : l.cap < B.length) (bA : Bd π res z l A)
    (bB : Bd π res z r B) (q : ℕ → ℝ) (hq : ∀ s < l.cap + l.cap,sv (Fin (2 ^ b)) y ((s + 1) / 2) (s / 2) ≤ q s)
    (hM : x * z / y * (cost z A B 0 + ∑ s ∈ range (l.cap + l.cap),q s * (cost z A B (s + 1) - cost z A B s)) ≤ M) : MoU π res Acc z (join b C l r) ≤ M:=by
  refine (MoU_le π res Acc hx hx0 hx1 hz hy y0 b C l r hb hc (fun j=>(A.getD j 0 : ℝ) / S) (fun j=>(B.getD j 0 : ℝ) / S) bA (fun j hj=>bB j (hc ▸ hj)) q hq
    fun s hs=>cost_mono hz mA mB lA lB s (by omega)).trans (le_trans (le_of_eq ?_) hM)
  simp only [cost,pow_zero,one_mul,Nat.zero_add,show (0 + 1) / 2=0 from rfl]
end
end ShrincsGolfCandidate.Match
open Finset BigOperators
namespace ShrincsGolfCandidate.Match.Cost
open Shp Pair
def fa (σ K r m : ℕ) : ℕ := σ + (K - σ) * (r + m - 1) / (r * m) + 1
noncomputable def uv (r E0 E1 s : ℕ) : ℕ := fn ((s + 1) / 2) fun n=>fn (s / 2) fun m=>cond (Nat.blt 0 m && Nat.ble n 8191)
 (fn (pwU E1 39 (n * (m * m))) fun K=>fn (fa S K r m) fun F=>up (pwU E0 26 (n * m)) F / W + 1) W
noncomputable def svF (y r : ℝ) (n m : ℕ) : ℝ :=
 Real.exp (-(y * n * m / r)) * (1 + (Real.exp (y ^ 2 * n / (2 * r) * m ^ 2) - 1) / m ^ 2 * (m + m * (m - 1) / r))
theorem fa_ge {X σ : ℝ} {σn K r m : ℕ} (hσ : σ = σn) (hr : 0 < r) (m0 : 0 < m) (x1 : 1 ≤ X) (g1 : X * σ ≤ K) :
    (1 + (X - 1) / m ^ 2 * (m + m * (m - 1) / r)) * σ ≤ (fa σn K r m : ℕ)∧0 ≤ 1 + (X - 1) / (m : ℝ) ^ 2 * (m + m * (m - 1) / r):=by
  subst hσ
  have r0 : (0 : ℝ) < r:=by exact_mod_cast hr
  have m1 : (1 : ℝ) ≤ m:=by exact_mod_cast m0
  have m0' : (0 : ℝ) < m := by linarith
  have SK : σn ≤ K:=by
    have : (σn : ℝ) ≤ K:=le_trans (by nlinarith [Nat.cast_nonneg (α := ℝ) σn]) g1
    exact_mod_cast this
  constructor
  · have d : (((K - σn) * (r + m - 1) : ℕ) : ℝ) ≤ ((r * m : ℕ) : ℝ) * (((K - σn) * (r + m - 1) / (r * m) + 1 : ℕ) : ℝ):=by
      exact_mod_cast (Nat.lt_mul_div_succ _ (Nat.mul_pos hr m0)).le
    have c1 : ((r + m - 1 : ℕ) : ℝ)=r + m - 1:=by rw [Nat.cast_sub (by omega)]; push_cast; ring
    have d' : (X - 1) * σn * (r + m - 1) / (r * m) ≤ (((K - σn) * (r + m - 1) / (r * m) + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      refine le_trans ?_ (d.trans (le_of_eq (by rw [Nat.cast_mul r m]; ring)))
      rw [Nat.cast_mul,Nat.cast_sub SK,c1]
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have q : (1 + (X - 1) / m ^ 2 * (m + m * (m - 1) / r)) * σn = σn + (X - 1) * σn * (r + m - 1) / (r * m):=by field_simp; ring
    rw [q,fa,Nat.add_assoc,Nat.cast_add σn]
    linarith
  · have a : 0 ≤ (m : ℝ) * (m - 1) / r := div_nonneg (mul_nonneg m0'.le (by linarith)) r0.le
    have b : 0 ≤ (X - 1) / (m : ℝ) ^ 2:=div_nonneg (by linarith) (by positivity)
    positivity
theorem fn_eq' {β : Type} (n : ℕ) (k : ℕ → β) : fn n k = k n := by have h := fn_eq n k; exact h
theorem uv_ok {y p : ℝ} {r E0 E1 s : ℕ} (hr : 0 < r) (h0 : Real.exp (-(y / r)) * S ≤ E0) (h1 : Real.exp (y ^ 2 / (2 * r)) * S ≤ E1) (p1 : p ≤ 1)
    (hp : 0 < s / 2→ p ≤ svF y r ((s + 1) / 2) (s / 2)) : p ≤ (uv r E0 E1 s : ℕ) / W:=by
  have w:=W_pos
  have S0:=S_pos
  unfold uv
  simp only [fn_eq']
  have mn : s / 2 ≤ (s + 1) / 2:=by omega
  generalize (s + 1) / 2=n at hp mn ⊢
  generalize s / 2=m at hp mn ⊢
  cases h : (Nat.blt 0 m && Nat.ble n 8191)
  · rw [cond_false,div_self w.ne']; exact p1
  rw [Bool.and_eq_true] at h
  have m0 : 0 < m:=Nat.le_of_ble_eq_true h.1
  have n1 : n ≤ 8191:=Nat.le_of_ble_eq_true h.2
  have b1 : n * m < 2 ^ 26:=lt_of_le_of_lt (Nat.mul_le_mul n1 (mn.trans n1)) (by norm_num)
  have b2 : n * (m * m) < 2 ^ 39:=lt_of_le_of_lt (Nat.mul_le_mul n1 (Nat.mul_le_mul (mn.trans n1) (mn.trans n1))) (by norm_num)
  have g0:=pwU_ge (Real.exp_pos _).le h0 26 (n * m) b1
  have g1:=pwU_ge (Real.exp_pos _).le h1 39 (n * (m * m)) b2
  rw [← Real.exp_nat_mul] at g0 g1
  have e0 : ((n * m : ℕ) : ℝ) * -(y / r) = -(y * n * m / r):=by push_cast; ring
  have e1 : ((n * (m * m) : ℕ) : ℝ) * (y ^ 2 / (2 * r))=y ^ 2 * n / (2 * r) * m ^ 2:=by push_cast; ring
  rw [e0] at g0
  rw [e1] at g1
  obtain ⟨gF,f0⟩:=fa_ge rfl hr m0 (Real.one_le_exp (by positivity)) g1
  have hp:=hp m0
  have key:=up_ge (Real.exp_pos _).le f0 g0 gF
  change p ≤ _ at hp
  unfold svF at hp
  generalize up (pwU E0 26 (n * m)) (fa S (pwU E1 39 (n * (m * m))) r m)=Q at key ⊢
  have h3 : (Q : ℝ) ≤ W * ((Q / W + 1 : ℕ) : ℝ):=by exact_mod_cast (Nat.lt_mul_div_succ Q (by decide : 0 < W)).le
  have SW : (S : ℝ)=W * W:=by norm_num [S,W]
  rw [cond_true,le_div_iff₀ w]
  have : p * W * W ≤ ((Q / W + 1 : ℕ) : ℝ) * W:=by
    rw [mul_assoc,← SW]
    have:=mul_le_mul_of_nonneg_right hp S0.le
    linarith
  exact le_of_mul_le_mul_right this w
structure Jn where
 (b C B yn yu E0 E1 R0 R : ℕ)
def Tt : ℕ := 2 ^ 144
noncomputable def Jn.ok (J : Jn) (za zn : ℕ) : Bool :=
 Nat.ble J.B Tt && (Nat.blt 0 J.yn && (Nat.ble (J.yn * Tt + (Tt - J.B) * zn) (S * Tt) && (Nat.ble (S * Tt) (J.yu * Tt + (Tt - J.B) * za) &&
 (Nat.ble J.yu S && (Nat.ble (2 ^ J.b * 2 ^ J.b * S * S + J.yn * J.yn) (2 ^ J.b * 2 ^ J.b * J.E0 * S + 2 ^ J.b * S * J.yn) &&
 (Nat.ble (S * ((2 * 2 ^ J.b * S * S) * (2 * 2 ^ J.b * S * S) + (2 * 2 ^ J.b * S * S) * (J.yu * J.yu) + (J.yu * J.yu) * (J.yu * J.yu)))
  (J.E1 * ((2 * 2 ^ J.b * S * S) * (2 * 2 ^ J.b * S * S))) &&
 Nat.ble (J.B * zn * J.R0) (J.R * Tt * J.yn)))))))
theorem num_core {σ T r B yn yu E0 E1 R0 R za zn : ℕ} (σ0 : 0 < σ) (T0 : 0 < T) (r0 : 0 < r) (h1 : B ≤ T) (h2 : 0 < yn) (h3 : yn * T + (T - B) * zn ≤ σ * T) (h4 : σ * T ≤ yu * T + (T - B) * za)
    (h5 : yu ≤ σ) (h6 : r * r * σ * σ + yn * yn ≤ r * r * E0 * σ + r * σ * yn)
    (h7 : σ * ((2 * r * σ * σ) * (2 * r * σ * σ) + (2 * r * σ * σ) * (yu * yu) + (yu * yu) * (yu * yu)) ≤ E1 * ((2 * r * σ * σ) * (2 * r * σ * σ))) (h8 : B * zn * R0 ≤ R * T * yn)
    {z x y : ℝ} (hz : 0 ≤ z) (ha : za ≤ z * σ) (hn : z * σ ≤ zn) (hx : x=(B : ℝ) / T) (hy : y=1 - (1 - x) * z) :
    (x ≤ 1∧0 < y∧y ≤ 1)∧Real.exp (-(y / r)) * σ ≤ E0∧Real.exp (y ^ 2 / (2 * r)) * σ ≤ E1∧x * z / y * (R0 / σ) ≤ R / σ := by
  have h3 : (yn : ℝ) * T + (T - B) * zn ≤ σ * T:=by rw [← Nat.cast_sub h1]; exact_mod_cast h3
  have h4 : (σ : ℝ) * T ≤ yu * T + (T - B) * za:=by rw [← Nat.cast_sub h1]; exact_mod_cast h4
  have h5 : (yu : ℝ) ≤ σ := by exact_mod_cast h5
  have h6 : (r : ℝ) * r * σ * σ + yn * yn ≤ r * r * E0 * σ + r * σ * yn:=by exact_mod_cast h6
  have h7 : (σ : ℝ) * ((2 * r * σ * σ) * (2 * r * σ * σ) + (2 * r * σ * σ) * (yu * yu) + (yu * yu) * (yu * yu)) ≤ E1 * ((2 * r * σ * σ) * (2 * r * σ * σ)):=by exact_mod_cast h7
  have h8 : (B : ℝ) * zn * R0 ≤ R * T * yn:=by exact_mod_cast h8
  have h1 : (B : ℝ) ≤ T:=by exact_mod_cast h1
  have r1 : (1 : ℝ) ≤ r:=by exact_mod_cast r0
  have r0 : (0 : ℝ) < r:=by linarith
  have s : (0 : ℝ) < σ := by exact_mod_cast σ0
  have T0 : (0 : ℝ) < T:=by exact_mod_cast T0
  have h2 : (0 : ℝ) < yn:=by exact_mod_cast h2
  have x1 : x ≤ 1:=by rw [hx]; exact (div_le_one T0).2 h1
  have x0 : 0 ≤ x:=by rw [hx]; positivity
  have eB : (B : ℝ)=x * T:=by rw [hx,div_mul_cancel₀ _ T0.ne']
  rw [eB] at h3 h4 h8
  have l1 : (yn : ℝ) ≤ y * σ := by
    have a : (1 - x) * (z * σ) ≤ (1 - x) * zn:=mul_le_mul_of_nonneg_left hn (by linarith)
    have b : T * (yn + (1 - x) * zn) ≤ T * σ := by linarith
    have:=le_of_mul_le_mul_left b T0
    rw [hy]; linarith
  have l2 : y * σ ≤ yu:=by
    have a : (1 - x) * (za : ℝ) ≤ (1 - x) * (z * σ):=mul_le_mul_of_nonneg_left ha (by linarith)
    have b : T * (σ : ℝ) ≤ T * (yu + (1 - x) * za):=by linarith
    have:=le_of_mul_le_mul_left b T0
    rw [hy]; linarith
  have y0 : 0 < y:=pos_of_mul_pos_left (h2.trans_le l1) s.le
  have y1 : y ≤ 1:=le_of_mul_le_mul_right ((l2.trans h5).trans (one_mul _).ge) s
  have ynσ : (yn : ℝ) ≤ σ := (l1.trans l2).trans h5
  have ex : ∀ t : ℝ,|t| ≤ 1→ Real.exp t ≤ 1 + t + t ^ 2:=fun t ht=>by have:=(abs_le.1 (Real.abs_exp_sub_one_sub_id_le ht)).2; linarith
  refine ⟨⟨x1,y0,y1⟩,?_,?_,?_⟩
  · obtain ⟨t,ht⟩ : ∃ t : ℝ,t=yn / σ / r:=⟨_,rfl⟩
    have t0 : 0 ≤ t:=by rw [ht]; positivity
    have t1 : t ≤ 1:=by rw [ht,div_le_one r0]; exact ((div_le_one s).2 ynσ).trans r1
    have a : Real.exp (-(y / r)) ≤ Real.exp (-t):=Real.exp_le_exp.2 (neg_le_neg (by rw [ht]; exact div_le_div_of_nonneg_right ((div_le_iff₀ s).2 l1) r0.le))
    refine (mul_le_mul_of_nonneg_right (a.trans (ex (-t) (by rw [abs_neg,abs_of_nonneg t0]; exact t1))) s.le).trans ?_
    have q : (1 + -t + (-t) ^ 2) * σ = ((r : ℝ) * r * σ * σ + yn * yn - r * σ * yn) / (r * r * σ):=by rw [ht]; field_simp; ring
    rw [q,div_le_iff₀ (by positivity)]
    linarith
  · obtain ⟨d,hd⟩ : ∃ d : ℝ,d=2 * r * σ * σ := ⟨_,rfl⟩
    obtain ⟨c,hc⟩ : ∃ c : ℝ,c=yu * yu:=⟨_,rfl⟩
    rw [← hd,← hc] at h7
    have d0 : 0 < d:=by rw [hd]; positivity
    have c0 : 0 ≤ c:=by rw [hc]; positivity
    have cd : c ≤ d:=by
      have : c ≤ σ * σ := by rw [hc]; exact mul_le_mul h5 h5 (Nat.cast_nonneg _) s.le
      rw [hd]; nlinarith [mul_pos s s]
    have a : y ^ 2 / (2 * r) ≤ c / d:=by
      have : (y * σ) * (y * σ) ≤ c:=by rw [hc]; exact mul_le_mul l2 l2 (by positivity) (Nat.cast_nonneg _)
      rw [div_le_div_iff₀ (by positivity) d0,hd]
      have:=mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 * r)
      exact (le_of_eq (by ring)).trans this
    have t0 : 0 ≤ c / d:=by positivity
    refine (mul_le_mul_of_nonneg_right ((Real.exp_le_exp.2 a).trans (ex _ (by rw [abs_of_nonneg t0]; exact (div_le_one d0).2 cd))) s.le).trans ?_
    have q : (1 + c / d + (c / d) ^ 2) * σ = σ * (d * d + d * c + c * c) / (d * d):=by field_simp
    rw [q,div_le_iff₀ (by positivity)]
    exact h7
  · have a : x * z * R0 * T ≤ R * y * T:=by
      have b1 : x * T * (z * σ) * R0 ≤ x * T * zn * R0:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by positivity)) (Nat.cast_nonneg _)
      have b2 : (R : ℝ) * T * yn ≤ R * T * (y * σ):=mul_le_mul_of_nonneg_left l1 (by positivity)
      have : (x * z * R0 * T) * σ ≤ (R * y * T) * σ := by linarith
      exact le_of_mul_le_mul_right this s
    have a:=le_of_mul_le_mul_right a T0
    rw [← mul_div_assoc,div_le_div_iff_of_pos_right s,div_mul_eq_mul_div,div_le_iff₀ y0]
    exact a
structure Jn.Good (J : Jn) (z x y : ℝ) : Prop where
 x1 : x ≤ 1
 y0 : 0 < y
 y1 : y ≤ 1
 e0 : Real.exp (-(y / (2 ^ J.b : ℕ))) * S ≤ J.E0
 e1 : Real.exp (y ^ 2 / (2 * (2 ^ J.b : ℕ))) * S ≤ J.E1
 mul : x * z / y * (J.R0 / S) ≤ J.R / S
theorem Jn.good {J : Jn} {za zn : ℕ} (h : J.ok za zn=true) {z x y : ℝ} (hz : 1 ≤ z) (ha : za ≤ z * S) (hn : z * S ≤ zn) (hx : x=(J.B : ℝ) / Tt) (hy : y=1 - (1 - x) * z) : J.Good z x y:=by
  obtain ⟨h1,h⟩:=Bool.and_eq_true_iff.1 h
  obtain ⟨h2,h⟩:=Bool.and_eq_true_iff.1 h
  obtain ⟨h3,h⟩:=Bool.and_eq_true_iff.1 h
  obtain ⟨h4,h⟩:=Bool.and_eq_true_iff.1 h
  obtain ⟨h5,h⟩:=Bool.and_eq_true_iff.1 h
  obtain ⟨h6,h⟩:=Bool.and_eq_true_iff.1 h
  obtain ⟨h7,h8⟩:=Bool.and_eq_true_iff.1 h
  obtain ⟨⟨a, b, c⟩, d, e, f⟩ := num_core (by decide : 0 < S) (by decide : 0 < Tt) (pow_pos (by decide) J.b) (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2) (Nat.le_of_ble_eq_true h3)
    (Nat.le_of_ble_eq_true h4) (Nat.le_of_ble_eq_true h5) (Nat.le_of_ble_eq_true h6) (Nat.le_of_ble_eq_true h7) (Nat.le_of_ble_eq_true h8) (by linarith) ha hn hx hy
  exact ⟨a,b,c,d,e,f⟩
noncomputable def rtU (za zn : ℕ) (J : Jn) (A D : List ℕ) : Bool :=
 J.ok za zn && (Nat.blt J.C A.length && Nat.blt J.C D.length && Nat.blt 0 J.C &&
  (fun G=>Nat.ble (run (uv (2 ^ J.b) J.E0 J.E1) (lastG G 0) (thin 400 G 2 2) W 0) (J.R0 * W)) (grid Nat.add zn J.C A D))
theorem rtU_ok {za zn : ℕ} {J : Jn} {A D : List ℕ} (h : rtU za zn J A D=true) {z x y : ℝ} (hz : 1 ≤ z) (ha : za ≤ z * S) (hn : z * S ≤ zn) (hx : x=(J.B : ℝ) / Tt)
    (hy : y=1 - (1 - x) * z) (hA : Mon A) (hD : Mon D) {P : ℕ → ℝ} (P1 : P 0 ≤ 1) (hP : ∀ s t,s ≤ t→ P t ≤ P s)
    (hF : ∀ s,0 < s / 2→ P s ≤ svF y (2 ^ J.b : ℕ) ((s + 1) / 2) (s / 2)) :
    (J.C < A.length∧J.C < D.length)∧x * z / y * (cost z A D 0 + ∑ s ∈ range (2 * J.C),P s * (cost z A D (s + 1) - cost z A D s)) ≤ J.R / S:=by
  obtain ⟨h0,h⟩:=Bool.and_eq_true_iff.1 h
  obtain ⟨h,h4⟩:=Bool.and_eq_true_iff.1 h
  obtain ⟨h,h3⟩:=Bool.and_eq_true_iff.1 h
  obtain ⟨h1,h2⟩:=Bool.and_eq_true_iff.1 h
  have g:=J.good h0 hz ha hn hx hy
  have h1 : J.C < A.length:=Nat.le_of_ble_eq_true h1
  have h2 : J.C < D.length:=Nat.le_of_ble_eq_true h2
  have h3 : 0 < J.C:=Nat.le_of_ble_eq_true h3
  have w:=W_pos
  have s0:=S_pos
  have K1 : ∀ s,2 ≤ s→ Ky Nat.add s < Ky Nat.add (s + 1):=fun s _=>by rw [Kadd,Kadd]; omega
  have hg:=grid_ok Nat.add (by linarith) hn h3 h1 h2
  have c0 : 0 ≤ cost z A D 0:=by unfold cost; positivity
  have key:=run_ok (cost_mono hz hA hD h1 h2) hP (u:=uv (2 ^ J.b) J.E0 J.E1) (fun s _=>by
      rw [Kadd]; exact uv_ok (by positivity) g.e0 g.e1 ((hP 0 s (Nat.zero_le s)).trans P1) (hF s)) (lastG_ok 0 hg (Or.inr (by omega)))
    (fun s t h=>by rw [Kadd,Kadd] at h; exact h.le) _ 0 0 W 0 (thin_ok K1 400 2 le_rfl (by rw [Kadd]; omega) hg)
    (by rw [Kadd]) (Nat.zero_le _) (by rw [div_self w.ne']; exact P1)
  have h4 : ((run (uv (2 ^ J.b) J.E0 J.E1) (lastG (grid Nat.add zn J.C A D) 0) (thin 400 (grid Nat.add zn J.C A D) 2 2) W 0 : ℕ) : ℝ) ≤ ((J.R0 * W : ℕ) : ℝ) :=
    Nat.cast_le.2 (Nat.le_of_ble_eq_true h4)
  have key:=le_trans key h4
  rw [Nat.cast_zero,zero_add,div_self w.ne',one_mul,Dd,← range_eq_Ico,Nat.cast_mul] at key
  have k2 : cost z A D 0 + ∑ s ∈ range (2 * J.C),P s * (cost z A D (s + 1) - cost z A D s) ≤ J.R0 / S:=by
    rw [le_div_iff₀ s0]
    refine le_of_mul_le_mul_left ?_ w
    linarith
  have x0 : 0 ≤ x:=by rw [hx]; positivity
  exact ⟨⟨h1,h2⟩,(mul_le_mul_of_nonneg_left k2 (div_nonneg (mul_nonneg x0 (by linarith)) g.y0.le)).trans g.mul⟩
end ShrincsGolfCandidate.Match.Cost
open Finset BigOperators
namespace ShrincsGolfCandidate.Match
open Shp Cost
theorem sv_anti {R : Type} [Fintype R] [DecidableEq R] [Nonempty R] {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) {n n' m m' : ℕ} (hn : n ≤ n') (hm : m ≤ m') : sv R y n' m' ≤ sv R y n m := by
  classical
  have pull : ∀ {a a' : ℕ} (h : a ≤ a') (F : (Fin a → R) → ℝ), (𝔼 g : Fin a' → R, F fun i => g (Fin.castLE h i)) = 𝔼 g, F g := fun h F =>
    ex_pull (V:=R) (R:=R) id (fun a=>by simp [filter_eq']) _ (Fin.castLE_injective h) F
  unfold sv
  rw [ex_prod,ex_prod,← pull hn]
  refine ex_le_ex fun f => ?_
  rw [← pull hm]
  refine ex_le_ex fun g=>pow_le_pow_of_le_one (by linarith) (by linarith) ?_
  refine card_le_card_of_injOn (fun p=>(Fin.castLE hn p.1,Fin.castLE hm p.2)) (fun p hp => ?_) fun p _ q _ h => ?_
  · simpa using hp
  · exact Prod.ext (Fin.castLE_injective hn (congrArg Prod.fst h)) (Fin.castLE_injective hm (congrArg Prod.snd h))
section
variable {V N : Type} [Fintype V] [DecidableEq V] [Fintype N] [DecidableEq N] {π : V→ N} {res : ∀ b,N→ Fin (2 ^ b)} {Acc : V→ Bool}
theorem MoU_rt [Nonempty V] {za zn : ℕ} {J : Jn} {A D : List ℕ} (h : rtU za zn J A D=true) {z : ℝ} (hz : 1 ≤ z) (ha : za ≤ z * S) (hn : z * S ≤ zn)
    (hx : (𝔼 v,if Acc v then (1 : ℝ) else 0)=(J.B : ℝ) / Tt) {C : ℕ} {l r : Shp} (hb : Bal fun v=>res J.b (π v)) (hc : l.cap=r.cap) (hC : l.cap ≤ J.C) (mA : Mon A) (mD : Mon D)
    (bA : Bd π res z l A) (bD : Bd π res z r D) : MoU π res Acc z (join J.b C l r) ≤ J.R / S:=by
  have g:=J.good (Bool.and_eq_true_iff.1 h).1 hz ha hn rfl rfl
  have x0 : (0 : ℝ) ≤ (J.B : ℝ) / Tt:=by positivity
  have anti : ∀ s t,s ≤ t→ sv (Fin (2 ^ J.b)) (1 - (1 - (J.B : ℝ) / Tt) * z) ((t + 1) / 2) (t / 2) ≤ sv (Fin (2 ^ J.b)) (1 - (1 - (J.B : ℝ) / Tt) * z) ((s + 1) / 2) (s / 2) :=
    fun s t h=>sv_anti g.y0.le g.y1 (by omega) (by omega)
  have s1 : ∀ n m,0 ≤ sv (Fin (2 ^ J.b)) (1 - (1 - (J.B : ℝ) / Tt) * z) n m:=fun n m=>expect_nonneg fun _ _=>pow_nonneg (by linarith [g.y1]) _
  obtain ⟨⟨lA,lD⟩,key⟩:=rtU_ok h hz ha hn rfl rfl mA mD (P:=fun s=>sv (Fin (2 ^ J.b)) (1 - (1 - (J.B : ℝ) / Tt) * z) ((s + 1) / 2) (s / 2))
    (le_of_eq (by simp [sv,cnt])) anti fun s hs=>(sv_le g.y0.le g.y1 _ _ hs (r:=((2 ^ J.b : ℕ) : ℝ)) (by rw [Fintype.card_fin])).trans (le_of_eq rfl)
  refine MoU_tab hx x0 g.x1 hz rfl g.y0 hb hc mA mD (by omega) (by omega) bA bD _ (fun s _=>le_rfl) (le_trans ?_ key)
  refine mul_le_mul_of_nonneg_left (add_le_add_right (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun s hs _ => ?_) _) (div_nonneg (mul_nonneg x0 (by linarith)) g.y0.le)
  exact mul_nonneg (s1 _ _) (sub_nonneg.2 (cost_mono hz mA mD lA lD s (mem_range.1 hs)))
end
end ShrincsGolfCandidate.Match
end
section
set_option Elab.async false
namespace ShrincsGolfCandidate.Match.Cost.Folded
open Shp Pair
noncomputable def funN {β : Type} (n : ℕ) (k : ℕ → β) := k n
noncomputable def br {β : Type} (test : Bool) (t e : β) : β := Bool.rec e t test
noncomputable def one (v g q acc : ℕ) (k : ℕ → ℕ → ℕ) : ℕ :=
 funN v fun v=>br (Nat.blt v q) (funN (Nat.add acc (Nat.mul g (Nat.sub q v))) fun acc=>k v acc) (k q acc)
noncomputable def run (u : ℕ → ℕ) (gE : ℕ) (l : Pl) : ℕ → ℕ → ℕ :=
 Pl.rec (motive:=fun _ => ℕ → ℕ → ℕ) (fun q acc=>Nat.add acc (Nat.mul q gE)) (fun p g _ ih q acc=>one (u p) g q acc ih) l
noncomputable def run1 (u : ℕ → ℕ) (gE pc : ℕ) (cs l : Pl) : ℕ → ℕ → ℕ :=
 Pl.rec (motive:=fun _ => ℕ → ℕ → ℕ) (run u gE cs)
  (fun p g _ ih q acc=>br (Nat.blt p pc) (one (u p) g q acc ih) (run u gE cs q acc)) l
noncomputable def run0 (u : ℕ → ℕ) (gE pc T : ℕ) (cs : Pl) (rs : List ℕ) : Pl→ ℕ → ℕ → ℕ :=
 List.rec (motive:=fun _=>Pl→ ℕ → ℕ → ℕ) (run1 u gE pc cs)
  (fun r _ ih l=>Pl.rec (motive:=fun _ => ℕ → ℕ → ℕ) (run u gE cs)
   (fun p g t _ q acc=>br (Nat.blt p pc)
    (one (u p) g q acc fun q acc=>one (Nat.mul (ent r T) 4096) g q acc (ih t)) (run u gE cs q acc)) l) rs
noncomputable def cheb (X c1 p : ℕ) : ℕ := br (Nat.ble p X) W
 (funN (Nat.mul p c1) fun v=>funN (Nat.sub p X) fun d=>Nat.succ (Nat.div (Nat.mul v W) (Nat.add v (Nat.mul d d))))
noncomputable def feeFour (X c1 p : ℕ) : ℕ :=
  funN (Nat.mul p c1) fun v =>
  funN (Nat.sub p X) fun d =>
  funN (Nat.mul d d) fun D =>
  br (Nat.ble D v) W
   (funN (Nat.succ c1) fun c =>
    funN (Nat.mul v (Nat.add (Nat.add (Nat.mul 2 v) (Nat.mul 6 p)) (Nat.mul c c))) fun a =>
    funN (Nat.sub D v) fun u =>
    Nat.succ (Nat.div (Nat.mul a W) (Nat.add a (Nat.mul u u))))
noncomputable def jointFee (X c1 p : ℕ) : ℕ :=
  funN (cheb X c1 p) fun l => funN (feeFour X c1 p) fun r =>
  br (Nat.ble l r) l r
noncomputable def cells (c gE D M : ℕ) (rs : List ℕ) (G : Pl) (vs : List ℕ) : ℕ → ℕ → Pl→ Pl→ Bool :=
 List.rec (motive:=fun _ => ℕ → ℕ → Pl→ Pl→ Bool) (fun _ _ _ _=>true)
  (fun v _ ih T pv l cs=>fn (Nat.mul (Nat.pred T) c) fun X=>funN (Nat.add X (Nat.add (Nat.div X 8) (Nat.add (Nat.mul 16 c) M))) fun thr =>
   (fun (l cs : Pl)=>fn (headP cs) fun pc =>
    br (Nat.ble pv v) (br (Nat.ble
     (br (Nat.ble T 80) (run0 (jointFee X (Nat.pred c)) gE pc (Nat.pred T) cs rs G W 0) (run1 (jointFee X (Nat.pred c)) gE pc cs l W 0))
     (Nat.mul v W)) (fn (Nat.add T (br (Nat.blt T D) 1 (Nat.div T D))) fun T=>ih T v l cs) false) false)
    (dropP X l) (dropP thr cs)) vs
noncomputable def lev (z b C : ℕ) (A B vs : List ℕ) : Bool :=
 Nat.blt C A.length && Nat.blt C B.length && Nat.blt 0 C &&
   (fun G => fn (lastG G 0) fun gE => cells (2 ^ b) gE 200 (match b with | 4 => 2026 | 3 => 901 | 2 => 401 | _ => 0)
     (prow b) G vs 1 S G (thin 48 G 2 2)) (grid Nat.mul z C A B)
theorem br_eq {β} : @br β = @cond β := by funext test t e; cases test <;> rfl
theorem same : lev = ShrincsGolfCandidate.Match.Cost.lev := by
  unfold lev ShrincsGolfCandidate.Match.Cost.lev
  unfold cells ShrincsGolfCandidate.Match.Cost.cells run0 ShrincsGolfCandidate.Match.Cost.run0 run1 ShrincsGolfCandidate.Match.Cost.run1 run ShrincsGolfCandidate.Match.Cost.run one ShrincsGolfCandidate.Match.Cost.one jointFee ShrincsGolfCandidate.Match.Cost.jointFee feeFour ShrincsGolfCandidate.Match.Cost.feeFour cheb ShrincsGolfCandidate.Match.Cost.cheb
  simp only [br_eq]
  <;> rfl
end ShrincsGolfCandidate.Match.Cost.Folded
namespace A156.Tilt
private def dS4 (a w m:Nat):Nat→Nat→List Nat|0,_=>[a]|n+1,b=>match (a+(b&&&m))+1 with|0=>[a]|a'+1=>match (b>>>w)+1 with|0=>[a]|b'+1=>a::dS4 a' w m n b'
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
open Shp
def v43:List ℕ:=dS4 0x10000635e22033aa9 46 70368744177663 558 0xc6c47a2c554c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b114e635ea00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c42d05617c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b1019c7cb400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c3dfde8b9c00000000000000000000000000000000000000000000000000000000000000000000000000000000c6c3b94b2be800000000000000000000000000000000000000000000000000000000000000000000000000000000c6c392b7d3b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c36c2482f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c3459139b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c31efdf7f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b0be1aaf6b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c2d1d78ae400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b0aad117e50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c284b13bc40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c25e1e1f740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c2378b0a9800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c210f7fd400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b07a993dd8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c1c3d1f900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c19d3f0218000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c176ac12b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b054064ab10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c129864a500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c102f371600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c0dc609fec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b02d73757c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c08f3b137000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c068a8586c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c04215a4ec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b006e0be39000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bff4f05454000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bfce5db748000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bfa7cb21b400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031afe04e24e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bf5aa60d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bf34138de40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bf0d811640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031afb9bba98700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bec05c3d7800000000000000000000000000000000000000000000000000000000000000000000000000000000c6be99c9dc4800000000000000000000000000000000000000000000000000000000000000000000000000000000c6be733782980000000000000000000000000000000000000000000000000000000000000000000031af93294c1a000000000000000000000000000000000000000000000000000000000000000000000c6be2612e5ac000000000000000000000000000000000000000000000000000000000c6bdff80a274000000000000000000000000000000000000000000000000000000000c6bdd8ee66b000000000000000000000000000000000000000000000031af6c970c9d0000000000000000000000000000000000000000000000c6bd8bca05ac0000000000000000000000000000000000c6bd6537e0600000000000000000000000000000000000c6bd3ea5c294000000000000000000000031af4604eb1100000000000000000000000c6bcf1819d6c00000000000c6bccaef961800000000000c6bca45d963f1af1f72e777
theorem c43 : lev 0x1000031af0c2a2293 0 28 t0 t0 v43=true:=by rw [← ShrincsGolfCandidate.Match.Cost.Folded.same]; decide +kernel
def v44:List ℕ:=dS4 0x1000b17fa35bc5854 51 2251799813685247 760 0x14802b630d7d228ffcad0ffe6052291c0236938a8bfb5f0a8c315e2bb1259b7a2c235c49b7124591bed1896bd8b0aad40e495d15e05129c161c2b635495de454562606179f4e0ab90fb5687c415c175fc2476e2af04b129d3e45609428383538ab23dbbab8271555c82faba3225eee892aac8c4be737136a110997ea1a8e6b313efdd361e92a28e626d851d485199048f3c9e0a493a968112314663e1555eea286e6ecff0d2c503b3ce1c82809f7cc36d3adf13d9175bd990028189485966b4508b385da6ec09f5cb22c75df1399267dd19fa27925d20654244f0c43003af609e165d6992f313cdd10c6f08028dcc90a8da90549987f0d2f28aba95aa0a8bf153552ccd9eba2aa024434d38449f2d3a775ad892befad3416f1239fdf0418e0244b92970a09c4860c0b3a6af09368f85a77721253d5b87df6023c8857072818486b6c1f8f5109071757f5e39120bf958d005824b9f329749ac4c1c007037d509b6ab7a4b8c01389f74a8762626ee51887cd1c4d41629e36aa8974dc7712377130c15641af5c25e08cf793b704b6a1573cd0709706a889dcff1332f503b1b5625f1c312366804b570a67b091893c2c658913812c8e63eadc5e25c6d55e5afe842e814c8f0ff08961983bfcc3116446a8df4b622d597d7dc38c456f48271841889bacb945c8b111b8da6155762167ed1a0422043b4b34a37c4886ea78eb856410ca6afb076d022033bc472d8c44592d7040540872c06a9a27010d213beb4c6a21827d7946360418a00579d668867ea82bb314113b488d390fe2388384991fc8486121c1222009153d84b59ac12175d9f989ce23f80cebea060475d1c5909aa08aebad83d98d11a9e3cc49ff4232d4a5ecd97c46140bb410e588e227be7e27911caae95e2102233dfd76c929846127e3bcc2188bb4d3dc292c0e2daa778c4f21d3e8f244c9c83be3e1cd536987b5938ceb78b0fada25abd4381f9244d666dc83f3597c3ba7a87db77eb5f4c20f9c0a642068c1f0bf227ab5f43c2a6ddee57407b27054413aa0f552a030602c1e875240c18643d194b54042907c8a8a11fd840f731e442201c1eb17a013e9f43d0499b19d8a879d398ab2d220eceda07c3ac81e84edfef75d83e37990870850802cbd9de54e106049c63edf42101eac73da7c4214d04596790837fd5c031b010543f9cf0c8a1fa36dc3c000440b3f774e298880c6e97e0e60100349b1329be1ff5520459394402b3052037b0827bac8a8c6d101ced8de4196200c972ab37ec3e06b86dbf87880403f3b23f10d15a3d48fbfe1ad4c6d20e7e4369c011c000586e3fd054adf50dd13db2874141b94255033ed836e6c27675d706d2ccc6e6c920d1e21871d8761b1fb6a7e836035f6fe8f537486b77708f390d0d6335d2ec8f21ab48505d4c1c3580317047c286d074c1984b70d8ac9c6647701ae21e90a396433717c3d3dbc86b4638c407b10d63916a667061b2f401d05f3437dbc053d4bf071f44602879d0e669920f12ec1ce5b32785ce439aef74690b2872ce8e5f71dc0dcb83ed366b41c86210bcaac038b03c32e24b070c50c3ed9740e091762875ee1bfa0a385119837dbbd131858870d63bda592d0e4303848065c1b1db8d72dc94387596711ce48706e19167df80e064fde5179a1c3ba9ee20ab83a0b96db68d4076ccae5eae680f1188ba6c0541e48ad17365c83a52f4965d90878f974e3fc5e0f072cbe7d4981ddbbbfea07c42c7fd72ba573858baf582142d0b0ef950d2d0a1609c029e5d102bf79f838914057eb5105e0390a64478295cd61690ed1f9cde42d02698bf20805959dd98b17f0b19b79badd74161972d1093802c2cf6103d480582b5976b4bb0b170fa19719a16ae23824aaf02e64bebb8c048597a4780e8910bf16cf9ef30017f0871c610482fe96fcfb91685f75583d2df50bdf050a85b24179b9cd25667c2f04ec30512185da3485bb5d20ba751e0e88941737e51e34b442b9cfced8df705d35521d7a1d0b9e0ac0762d017452e9d4129c2f5ffff07f5985e4b3656520e0bb6936c3e98a17502a600b1042e91643c9fad05ebbc30c4d600b82ceeabe4ee18c872414daec3216edd614cc06489fe02683b0c8ebdf8a61841906a85d3824031cc963372d18630c10a966330c50e9b138f921889c521388a02e4b452f873d8621e84ee75fd0c37a6d3891fc185c7adf3f8d4309c913500d00622323e44d890c6cbc2a0fb1218a205e2850ac30fefd2d0ac005cbed76c777a0c6b56546deb4196a46e79837033c96a7bf881068cdb739898c0d2b6f24f022c1a5839297cb5c3486e7b77b600688d2272d11b0c5be835e4e6211647a2394410229a9f57690184506acb4c148089a6cb617040112313031987022349eea76a084458c7c3b90708849a039eb0c11036c8233bf0220b6e86945e0448ef535e49607cbf2a45ffa6119047901db1022d5cf5878568454a1227ab9908a39805972de1134bfddb985022a66bbf6e5d0468bdc12882708f2609e2b2a212240c79c83f424a4a8ffe231049a09307bbb8087e4a46720c012a8bd0346a44252cb42288f004a465801c4b2093b91d83145c12612b7e2f8f424a89c6da797848e763ea4b4b0916f3ade5c46121e28cb99710241328150afb8482d8ef69ddc0814d127117a41228f2b48aa58243dcd969f778483233afd5b60912309e91e4a126b18f90ca1824d47eb126b3049362013990b0916ff2a1dcce123788adc33a424d66463c10c04b0bfe57e19d08b90a69f702c136a86611d7d4271cbab9fd9284e485d0a09af09cf224526e8a138b728c53ec8270276a3130a04daa7479e50509aad899e08d41343e350b15ec22c6c6da2b6604d6889ec9d20099bf2d49d7ea1331afa04f8c8262bbd22ffb504c498baed25d097fd9d2eeb1012fe73142656c25e6341039dc04d111a64b8b709b43ea734d7c11a78b485557c26c3198af69c84d4fb2e4d1b709c5b0aefb5a213e4c203692ac285e88fdcd0c051a287756b5f0a45469f195d8149cdb9455394293664ad524a04b34d6ab164e0a5d5d2ffab8414a3603be51e428ffd1f8d01a051b81804b0760a26014a4c9c61443bf61128e4284f42229b398508bf15796d408f4b9b12b61a1456d0c194b7828883a692a1a050d0c5fac54f0a4561d407a66149d17cffc6f8290323beac5f8522f2f0deb430a75b88a168261351603ad3dec2b8bee21f672857b5c497617a0af8471d2e5280af9c2850c0f415f2fbf9972782bccc163f05c05760ecc098e40ae3fb8d3265415c0ddda8b6c02b752cde24f3056a4f828409c0acc38a5536ec15879e91f3a982af8816deea0043dec1f2f54c0ae28267edcd815af9104760582b3773e06d7e056225fa129860ac4c958501c0157c0441715582adc37e59fb80558604b1d24c0aaaeb38bf96815518b6c4cf302aa9098332af0553074ce314e0aa25091fef64153e4a3edcfc02a7e1fc2a49f056496f2d3c220916977daec6c160ae81007ff02bd6e79f730305740e028048e0ae41be8524d815ebca92649082c457707911a0594cec97c4540b401cd1fa55016a864fbf73a82d93614c8e9905bae413623ae0b8486edd7a3c1715febe7da482e3a0795f53d05c7a07d677ea099f4fb70be141763067433e982ec0ea4fdab505d3b48cf43b20b9d804078b80172727dbb4a902e26be365a2005c0042adc8e00b76a68c269b016ea50a3ac4982db3067e691705b270aab031e0b5db8b5f602416ae3f924b1602d44d5de6ce2045575177071e0b83d581ba4e816f82845f42c82dcd3671c42c05b5d902447a20b64fd9d042a416be87eceeff82d68e6a2455a05aade9b37f460b57766597c9c16fbcbc7ce5882e7094036a1905cce2167d3b60b9c619021ffc17635dd8dc7f82f32b5b5184b04df0f51082a00c2d6ce945f401882c9feb6b4831344971a0f4062aadc57da460c5a1a5e9f88818b7744530b983169c78a1627062b7164257640c515b6c056c41894afb53e6703113bfccb98e061f878f590920c364958140a0142efac05ab603150b68e695f0623832e7fe820c3b0950abb201860156aeb9803098c37a45f0060ea448aaa340c1555aca4be0181d898d2b9883031c522a5d30603916ee49ba0c0285d71325017fd7c87dc8c82711b1f619f80616a510705a60c25b30552a88183ee0e3cfe9830b1f04f76750628a9a1c2ca40c643ad9a6ff018bf00bdc6cd831c6fedf160f0647e95184f1a0cadf09b40e641993d236de9b8338107d7fcbf06790411bc5640ad0720fa76d81a7848966023034eb82b89e11069b5543cc0200d303f504b2641a5001fc0ed30347aaf0470a5068a4688391c40d0a3ec94e1f419ffd11e46d2833d7f1bce92b06763f305e7d00a885c345b47c1a2c8485e45c034219b7639ac067e126429e360cf189a48ad9019d095012cfb03381d964c199066ce29e99a240cd44903b7044199f7aa8900183330ddcb199b0664bb626df160abd13447162819ff1ebc6b9d034d9e2f05f8a06bc6bcce524c0d92fdce35b781b5931ceabae0370f348b1c4206eb7fbf0798c0de58ef19cbfc1bde263e11d8037cfc659b20b05d8cabe412bc0e2d8689460c81c4160b2048b8384bed99884d07026181571b20df6acb9c42081bd1d10394d90376fbc0b5f2b06e7e1a6609de0dc4b86bc04ac1b755f9d27a482acd5a8d24df06fe0d47ba2560deb52a6d9bf81bb9e2ff915b8374396df456e06e35cc963e660dbe6c546b0101b6f27fcd0c6036c8f6ec49d506d70421b1e860dab0c64a72b417e79660ed1a839def80d011607496376c7f540ead4cb77edd01d89d19fb4aa83b5ea7030bcb077270e783fea0eec3a40f13401ddcb06cb29b0328cb8830bf907941739a99460f16a7b6eb9301e09b18b5a8d83bdc7c6b51900773c8eb2d9ae0ed7cc86b51481d92452ed1c703aefb7033ca6075804422c22c0bb5403dc2be81de739aa9dbc83b8149b0611a0769476f67cca0ec94717202a41d7ccdd42dac83ad5e76af14e07573ae16c2540eaf564757ac01da3d680aec2834055910c02d07f6d9be5f99e1001e19e75e94201a7bfab4eb0404d7edc192c0809d926c4400100edcb1465d8200c2e1b2a47840094237a10706c8828756084102f3bd8bca84202a00edfa0103ff263dfa25c07f419b2e1a560fdd091cb35dc1f979748fa7603ef328ae51d606682ac5e2de4100108042b3681fe780caddcf83f8beab4b8ec07e9e394ab1d00fc72e6eecf481f7a9e98da9b83f5f0f43973e06f4ef55409d210f1143710220224540baa124044d3af22b46c08a1729383ab81142a069116dc2277bf8ef181044cb9f2cddbe077435346d3ca1169a111399ec2294c515620d844c4abc52b620890d1c403a8a110995d82dbf821e8015c1a87843a5d60e158b06f093142a130113a8dcf89a60223d6348f2520445fe1a26a6c0882e69086e701104c9cc62a702286b692fbeb84637b914952f07e555abe47c612b55b2fae6082585a0e7a0ae84ad094dcef4509532eb7c9d20129b537c754782100a648c8e484ad4dee40e5c094cfcb13c93012752435ba47424bf20a4b3250493098d8d3650919357c7ab600fa622752e60c24f9869aa24f049838ff1b61e092ca1913c6f21243de0b6c03824c3ac25c41f842a59fdb4f2f09a840addbd5413e97faf9af6c2837727ea3dc85089280a329a0a0927722bcb21403b60e75ac82442ec11fd2185071865021050a0154573d53013dae1f7ceedc279c664845e484eb447c558f2089ee6c372f9013f1619a3a87427c7a170c1cb84f20c316d87909fbdf971ce2012b780346dda429e4ccab3e268548aafaf557e0add5529d265a15d784b78286428454619c293057a7b92b6c7e0ae0778e1e474159cb220336b42aea61c3390f04e0808695d2a0acae2022c370157cac38bc2102ac8622e352c8553c16feb99209db8390c6dda15ff5d9f9f6842ccfdee9202a85b0dfbe7b3810b9e4bf45e144160bd78a5f2ec2fb6ca73bc5a85eb04de6d6120bc0e58b442ee176401947493c2b79d9d8403985da3dbfe31ee0ba7761c6acce173a81ba500702b759162a99e85f79811892d20c2ea19c36f6018c4e71c169882fbd8e472c43066bc42e684e70cf69c51abf9219b626cd2e79430dbb8fd47590665b81c324f40cb5dbcf887cc194d3ca82b54430026b05069f865f2e22a21300cfaa04dcc7cc1a91ad24a07b03425d672af5806e3620fcc0ac0e16d1b63cb0a1b1280c3f8e183857800e631106fd2e000236c0de60fbe530721abe1d505e97c37dfeca60d330723f18050e530e185ae36010c1df8b99f53d943c6a08fe3e99877a65c2349710f8be3bdcd9841ec9d046bce303bedf3e7014907a4a1143f4260efaf8d3fe2141f9fa15db14b040d9cb9fb9c38800cf474f51f10bbc61f80950222390e043cbc430c765101d6087dacf3b36c310a28c6f6306822d6e3907ed5c47aa1b704c7b08fdd7494caf1127a66745e62224e011cedbb244be242ed046c0956639e84da21316e89ce93b02736824abe7485131bb5584490a3476a75970e14c51e120db6629e3d08a119b855be2277a93a0b0dffb1687fd16d169cc45a322df6a625ada285c7a820905670bfa2b80566af18af6545bbe343377a24ac27d86840c27e9fb50d331c24becc81c0214ebed6363a6a44ec3f5a876f2bfd4f6ea8f245cd3522f02088d6f2fad984416c916276888c43c938f13512f3b6de8450327f74a428ee585547d2acd8628ba021b9b254e19ca5813de29339b2edfdd54e8879e354a9d701574661071ccc4b033281e71b8
theorem c44 : lev 0x1000031af0c2a2293 8 775 (full 200 v43) (full 200 v43) v44=true:=by rw [← ShrincsGolfCandidate.Match.Cost.Folded.same]; decide +kernel
def v45:List ℕ:=dS4 0x1005e84c4115010fd 53 9007199254740991 1017 0x28acbb159ac0913a63d09a46708a34562ed0d6804ec534379443a28fbe222c95b51324791e575c909fe8df5c878804d108a00989142821f14caded013580ff38e4900a1457eca203284b4b26f10372e272dbc7d5b5b512ee98bb29faf09d0a46a1521a44d1b21e9206bc27774d188ca36135f1c40568c509801c9ff004dc4badac990c3be261573fe6ae90130f085e19c930998d9d2a9369c4d1c389ad57d4258c09c55390b12d471baae8438979e187d667dc4c0ddff187b3a26227dc95e248132e21dd60cf2898b8641ff7c204a68c25b708aa24e909632eb1612a6750032b3f8944302d157e6c4abb2567a0a46253425f2a44b312b7baa5c78ac8904f2b235185848899d3fff992243f67b5eec95123c6cb52ef7a891e9ff461043c4937d749a37d42492200f6445b125a27f83bb2308d69e914800804702da6be7dbe238359ae3b3a911cdf36b68d0d88eb574ae7c25047b07b0f7bfe823d990c30e8d612063a21b4f2088b0be22ccc7f045fb9a011c59e232b379d74eef11b1d25c158f688e1b6a33f02f4478f25124214023d9a40c3390f120369713bfb888a89ac6241b2c46744897d29a022fe1717c4647119f95ef166f608b3c476b2990446bae8caf8f5a22c0fcf4efd4e11d13f8ea9150084b087654fd70449ab4f366b20216305ac46bf01129fb938ba6308704f6b400050448222e28f5a6221d33314fd1f110ea8620e739089de53d78e55c410c189aa64b2214e9a1d42c331043c20307c76086362d248712c411be666b009e21d0465f6a8ef1074371e6667a8884761793987842cb8de318c1620c5cc14a442010233a52b90038841e537a580044149bd5a8942821266c9034deb107a38672cd008851edf1f61c8c426313a5281d2213a778cfcf670fe38993bce3907ee4bc6319f0c3fc674dad63da1fc363f4fa95b100102da5821087fa9e1d5a6eb040503d846e7062003907aab2ff102e6d78f2582880ad1265d6ff83dee1ede5745a1ec288127af130f77677ce001607bcf057cf4c643e157c27bb3141f1283cdfbb530f87c205efe5507cfdf42d940a83e5ee914a8c541f7761bb81a8c0feba6ace5c0b8782c1989a86a43cfa3dafd5a521e548a6bb1ec90f524fb78b3e487ac2156d0de4c3dffa926f1ed81ec4ee5a86e530f93e05225f4587b60f72c4ea283ea4a083ec83e1f30d73bbb3ca0ec8bf0e8f6da8767578b43ecf03b03e7d74490a1dc0b05fd56ec0ec650483ac20077887a7f5b4583b208d9ff6fc41dfb758be56320ee2bd47430b20789b3ad0c5f243c064536b96b81e491a65bdc6e0e3e268a6efe4072276a1c8c224391aaa4219d541c9de6504982a0e6860e8769aa0729e68af940c439cbd5664e0a81caf43653a8da0e849faab266807363c2045c9683a8aa741ca8f61d0962ddc5b690ddf49a248b1386e78449d6477c38199438b1f921be705f6608cc0e28fd35f090f0708b8499371ec3913267ddcb261c50702b0e2490e4d757924d4f071d63440acde039a5ac1dc3dd21c8440c13d3c30e6d402ea557f872624ec2393b03612c699619b41aca1a69efd180d85f0804436d86ba28ff328a0c367c1c883468a1b04ad6613e420db302800c7c986cbb244d69800371daa2a4c4441b5175f1856a60dd68ec21962706d44300770090379c1e7e41d381b8b9e9066e100d01ef6c2d59986811a5105ebc434030abd3cb9a1a1da099058160cfd683c73af1868fe69ff1b4b43400a45a59f041a80205c9e9030d5019a3283ab069ee6f96d3af035f83f26add461a9c34df632280da05197b990006be19eb029174363775eab4e121942d2d980be00c934744f0e68065d01ec305cf03251400220658199007ecb5e170c8fb33a11a25066ab12b2a7410325d85947ba0e19a17b2daf5c10caf13cb4ad2686728c2bade2443338954e7b2ba19b431c513d260cf110405b6b8866ed1dad51198344b63987b1a419c64b7520d000c02cb6f9755885ed00ce7a5708308c0a428fb8217c5556f069710c2fc1815632d85f701dc3e90e430d22daa9ac2c17ecc78942d500c3b7d242526385fb6fa9f03e883138b9d32863e185b81c56c68c0c62db7dd2d19862b85c296b73031da1a986c156190919479eff90c8e18d8c15200657443c976ae82da6b514c51a2173f0a01c13120b98e2db20ff605d4d0a4af79142eb8b4273b7f0175ca0f9c7b8b0bba55546a46e85d7d0f43693582f2581dd2d1b21746dc4f337b80bdc6b16cee1085e13f35dcf6c42fa59cbc810b01794edf487b690bf35b4bde25205ea7a7387f44c30097ef90d37a17981ea7e1b760c182273ef82805fe85037ad3302bcba01d69b1c158fe8919979c0b0acc1fb422a8565701289cfd82c44aeb0c592c15a6996324eff0b12d5809e83685799ef102bce42caface8b204a166ce1fe6048e0b2ecbae87cff05aaaf1d9fab282ce0bf83c6ae816d8c15b025f30b4cc0b45b98885b364a2c667d42e1f52881e71e170246f9fc2180ba083cc0aa6e05c3c01352fabc2eb18c76038281745b5ed6b3e40b9f22f4c5b90053599438ce3d028e3611b14a1c14fa1981a68730a5db021c49b00544060ea1751029a97207b6c2a1517ae9d73ffd0a78e3508cb1e85460b3d9822202a2f3985a478814dd8022298c60aa6e4ea0b996054ba36696f3482ae98941e89f8153d66cd1ebf70ac883e67fb038555a473e3adb02b1981089e5e61577757439acb0aa494118df19056cae9b70b7bc2b2f190666de615df5a568db630ad6562db590c0583b706a598bc264dc8b5e776413724f7d94ae609a7a1555122604d96536d551a4270b4193ea3a813d541c98c1a009d5b1100467404fe541c0c1a5c279b09df139a01419393022a5909f3cb91f2a23850a41653c4144276539f88da9c14467970948710a0e13da1fc808516343861b400286efa309ddce14675616fd8840a2952758f430051c0fc01faf7428d677889e894142a7f1bb50f20a4880316b2870522ef6f63c770295d98a8a79be1498d928cd00a0a682d2cf27e6852a9075a8cb8423daca3ed10aa11c4dfc9c9c0808cb00ebef369847c955f93861423de589f4082412178662b141408fa5c63227b0848e1b2ef7caac23fcc1134fb561256c34c3bfa5090d80efa2f19849967b2d2146823d87602d39ea128fc7fee5a37093d145c63fdb04aaaac9e11940255efacf46fac12c65388b602809714d190e75504b56d942755342615f8787efb61297dd502fd20099ec916882aa84c2e4e8abc30426c1dd2cee60c1323052dceb8e09c8868a3038a04dce532af97d427824bd8f4d8e138ce092126f609b757d70ce6784e8e062df7ee0279fc731d02ea13b2d4f2181c6083e396dfcbac84214015e6e6b020b2c26c1926e109dc622573dd083f60bd99729840b30a8c6f78c213d99e872c0410997d0308f1e085d46f62a2a90426ea2a1e725c21a9f2d37ce1c10aed5591c077086e6bd6e0ea604328561a7209421bf58364304e107faf7f1a04008747743c349c84444ecb1f436c21e5340e527aa112a9f6a963110887cb8deca48844f49c6895c9c227da56bce1941140906864522087bba81ae6508459f1f897d0d42349a6435e70811929e18b8ceb08dd70a663a190472bcd94e64ac238a4f20f1ce411fafe2b0618708ef64357e3ce84678e42e7561c24377acd43244121eaee68da980920c4989745d8488d2a355aa5024af0d46aaafc1242f65ae700107576ef8f0a3003a7e30795286c1c75c86deecbc0eaab029f5e9a0768d897d774e83ab90216530941db6d5e35cb760eb755ba7db170774ce6b228e983b115abd953701df7231c0a2800ed581c7ef1e10787a934dadaf039986966fbe901e665e4165cfa0f06a78046511079d6700df7cb03c3e8201c42501e929c1efdfd20f1fc33d866a707ac77f5847e583cc4569c8c1301ed06121eaa0a0ec4b8d3c940f07c7e8a4d412183daa12f8aeae01f56b6b1724da0f884a693a90307e618ed403af83ea47626e21641fd7bc182c63e0fc83340c069f07bff3cc1667803fdee5e586dd42062a140fb1ce100b554d8e802081f6a96b66708407380d2362f420a4aa21c1b6810325f44f2b8908315d5ec254a83ebd8bba16f0820f737d4840581067a7e69ece1083af58eac6ac041e01f86ed83c20f20ff61ba4e108f86ac417fe0840e6f8387db8429e1befa885417a315a6694500c8c0adeed4ed064fe0a6fc7d8031f6a0b71861c19679da193e520c92317712344065254d2d32ab832cb3e285feec19322b69aea360ccd7dfdf8f5306556971fd7278309fb92ccebd419b1600b8092a0cc254879f61c0676b2e75f1e8033241cf36435c19de6462719a20cea5c03954f906732320bcfe78345db5e2d3b5c19e54da211dc60d31ec89ac167063414075eaed83526174f3c1dc1ab76124b0e960d484e1b30de806bded787107383569719cefcdc1b05fd17e65ee0d786bbf6ab8306bea8b46548483687d49077fc419a9c06c75af60dd13bcb85f8706e10027f644d837814200d40c01bcd94614c57a0de0cb9b9411f07021ef3c9ef68378a9bbdc22881c21ab6c0d6ae0dee54ab6200406a96ce0bb6928387241ce810dc1c2b4d25e6e660e29310adc1570706b853a0d8f838d1e182996c01c190f664c23a0e3a0194925f40717f246917ee835a934f264f141cb03d7c9a83e0e47701db559e072569cf558d98397411cd2b1241caa89c1056dc0e5cb8571c53b073865cd92daa839b7dfd402fb81b12270486fea0eab7c84d35750754a3676979203aae114f52a801d80c6d9f01d40ec6db4986f910765f3a95881e027bf04eaf50f813cbad369be8c09fc8cbea1ae0048d1bd3328b002872e722bc318142256d37edda0a22eaf81c1a3050ec30c2526f0289e222c9becc14566d48b83fe0a2dc48d2c676051cc4cc0af03828d2a9d5e108014907335b6dfa0a3f0a25a435a052ab364737df0258f4836d023c14f1ca180bb320a6964f9dc977053e933b3e7fb029b91adac575815047fd7e23a60a73ec75822a60543e3419a9c4829e8c0eae2af81516339303b2c0a7fc13a49414054731b99d162026a44a658d0d4154def097926a0a9f51842dfe60551e4ffba9f682a8775020ffec154a7d17e4df20aa7cc38abffe0554fdb95b8df82ac047ece9d841562aa39325080aba7af947016055d8e125cc280277f88ad2d4f415c17903274b00ae950841f9c30572ef4ff303902bbd9e51b616815d90d15596ce0af637d8d906d057a49ff20ae602bf92034e9f5c15f8918139e240b03ab35f9f9905116f36c046382ca6a6a6b3438165627e1b099e0b2e839d4c046059af711d081c02ce55adc6e7bc168d8371b965c0b4892613160b05adcd1c011b502d68e8325252014b77ae5ceace0b8f0893c08e805d258f10bf5202e60d4fc65478175d253cba60c0ba226aac1df905dcaf6ccecee02eb39b8228be017894353789860bb7bd17951d00559fcfbf2d8202f84088d0793c17d83a0abf73a0be24b3076bea05f58e350067c82fb56bfcb3c9417dbce756c7460bfb88c59d6a105f9aa2d3f4618303008130f14015cfe762f76520c3baeaab8bb00614208301aa4030edf466695501858ec8e317fc0c3e5b2894cb5061c8d885a53f030f68149235bc1890d3853c8740b14b0ce83372063ec945b69600319c6bb48bd4c18f319c3cb9fa0c682118723ab063f196f8bbec831e450fd1f6d418feca56712980c8dcd1e61f6405a706a134fa8019a0f4b5f4a140cd60cbf55868065fd620fffcc0331ad1164fd2019c0d806182780cd4f043cefc60664ca2257a3003394190666e3819de75911a5880cdb6b2c824a4067242f02b5d60340326535d3b819ee6ebd683680cedfbc92d09a0685e4ed8848e03457431851f48158a538220c740d3913164641406a81c3dcb91f034fec8442f6681a6431c7ae2f00d4898c35bf8206a479353412d034c89697c73d01a812446e028c0d5da5cecc0ec06a4c67d33cce03519126e923c01ac6a4492e72c0d604ef8bcbce06a5ac48d2307035af962ac81c01604dbb1b62980d9743dfe6bb406ccb7358b2dd036cc29ddda3a81b48722924d800d97b4cb42fda06d9e8ba5f207036d2363c8cdb01b362116d3ec80daeb1a45c1a006e3fe4fe6321036b7b7d76b0d81b5e305cc6c5c0dcc35747115e06dfe65e92b2b036cc6989cee081b9db53bdb24c0b631e1529cee06f1802730ae1037cf15cb55eb01c08c5cf000cc0de4aad7fe17406f186dfa5874037e70c6b1f7001bd23da1dc6840ddf8193d2d4806ff00ba77af2037e29d77b7a181bc7ab569e2140e061f4e98728070766f592296037d39a7ab51281752ba4da25dc0e596a11f083c071d5e972d670038ee8344d7bd81cafc1541f9980e482539c7952071feb54d0539039798f0eff7c01caa65f6bd8600e4759292114807342259e7a17039a8043c4d4601c9f439c164500e72a1f9fb59a05da31943386f03a76b11c70f601d51543b688880ec2bd1bdd2200751992299fff03a973611cf5981d83c091355340eae2bd5abf3007587b7394fb403b5aaa80bb5a01db24279f44fc0ee21f4da429207846e5e940cb03c2c2fc8cf72818c6a8979d6040f70319b9b5ae07b525025a62303d8af8d43b2d01efffa4d85c300f7c5480b64f607b6cd4e7f3a103e3128530a3281f150985a10e40f763edf8187a07cb04c935f1303e57dccc5ef701efa9e41a72640cff05b8821aa07ebb5ede89e003ecce4a9c6df01f9c9395c2eb00fca421d34dec07d4a07c55cfa03f0f09076ba681f84aee1a84540fa52b76937d207e4fa18d48a503f3618503bfc81f648335403140fd8ce2ac8172066b23676350c0403215580cdf020550bb83e3441031447568d6e081671c89cbbc040b6e1c11a520204debda21250102970d1362e80815086da8b8404096b94d7ab70205d68db7376c102d3dcec21ee06c3395f4012c041d5d3ba4888820d4b4c2eb734106a11c9e75f408342c49fe7860418cb6b5f6d9820d9952815ff81066f36d423d00833c2737ebdb041bd312256e9020e33e716e5041082c1a63cc1206c17d6d53cc304380166ed3e2021c2c8cd32a1410e10cdb6b968087608f375703043ad9e08f65d821f26eb41c42410fd675da624e0883bbe6921aa044499bac1e610223009f3583840df67fc99653c08bd3c4618f0f04602853cb482822f3b46dab3ec118047ca5dab208c0743f1454c0461c94acfc9c0231c63354e79411909524219e408cc867195a6f0467d5ee2b0b701da19c4bcbfe81201c1569fb000904b58e301fd0480ca8fcf49c0241d5ff753ef0120991b5c4f06090bed01e49e80484f80293de802446628c475d4121ca906906de0786d12b724cb049e2e4640bc5024f4bcfa69f6c126d2b22cd26c0939a1dcfbc14049b1ff2b9aa0824ea4f896891c1273f6b856402093d9c6f55cf9049e7381ec637025063fd3aad400f966bdd756700974e7591f9c204bb69d9d1def025d177a6bbd6012f4b3841e56609791746a407104bfb86ac084e82605e99e7ab9c130c16322191a08164ea3c841704db106897a39026e350e0a2ce0136c1166ff42409ba4e1a3f2eb04dee27ff4ffc0270446e0e1524139383216739009ca0e4f5bd700424f28019d6302834521bb014c141abea7cff900a15f9fb6a9de050c257626a8182873e52cc8580144ac6f6dfd640a28d6ca63a1305173b6fcf04f82291c2c76a23414cc70e8fa6e60a65e5b0a874f05334225db1de82996b8d2ef08c14d3791deb8da0a6e14f67b7ff05383b01a6245024054dc5ea78c1553136c42c120aa60ac2f145905537ab99aedb02ab4f5ebda1c0155e85f06bb960ab0fb95bf40c055a593792301024e1ce6cc434c15d563098feb20ae5d944d70eb0573fdfe1d77902ba0a1719143815d3401b5b8ba0aecc7277979e057ac2ad50ea2025eb272cf5ebc1666b481692960b31939f85799059baa764624f82cfcbf63ebff0168c92b614cbe0b4d842fac42b05a9d7149c1aa0276a728a55d401736917fecfec0b9d675fe967b05d109548c7d402ea2bec7ca6841761bbf49dd5a0bbb7d49dd202053bda636f3db02feb085b453ec17ff3ef7251da0c05e58465f070605d6d3edf8b0303eb5d8a568c18299376eae8e0acdd631a9c610629d10afe7f0831531ad7bb40418b0d703fd2620c5e1711fa3b30632aa03937da82bf6ce62f80441959898a267a20caaa61ce0b610655b197b2799832bbe1d85e8a41965ae434732e0b69835bac8a70679a7b62f380033d657a8419f419f7edf02df5a0d05d6fa3ed2106894d064c56582f4b637b99da81acb4109c8c4e0d6ad26c9c0fd06b893f6f3e41035f35826003441b14deeba3b240c4dd2627714806eeda21cb0b98379afbcf809d41be5874f909c40dff0d46d114f070636ded1128033a1b889b18c81ca9041624e060e503d1394777072affde508408398654f5df8141ac3ce53cf42c0ea6fe94920f1075761097b41e83ae93a9d00aac1d940c926a3720dd274a3e44120786dc9977b6883c3aa8404324c1e3cd3c37a8b00df0d01206f2207bcb1641d90a83e2cf0ee3bcc01f3c7f31231c40fb31ebb66e1e074e945d30d3b04058130f27f782037bfe1f1e821032be165c1a30824669ae1c4283d1f4d969fc5c216337fa226d410c1302361a470869be4880a2583fc3de960126422384e5f49a80112015fd80680089b43aa2c59f0417261805c9bc232ceda8515ec11a8d096f3f2a08decedceee48843bcabb47006024342f9cce7d2123b07ffaff1b0930d0e3078a384697bb221374425d1f6eac0e6c13084b4a099bd099412c057b71049d4e82d110cc273016fd1f80413bc8a418089e09933e15762518509424577b80c287b718a8474413a05891bc1030a556b9e9607605324f340ce65429e890cf7e21414874a2c4a2b90abda2767ef0d056df60d2d03f42ac4f9aca82f6165c52b01dff50b4e536f6e8d185932370d0c4142e90cbb4dbf4e16fa761968b0f0bedf75cfdcaa860456ab04a3002fb0da57a86ba18a9ed4de534a0c76b9b1e4c9486342fb1f86ca0335d7b9059b3619b3b2dcd61de0d55aa621030006a7687c1ee5a8374a1d4cec4341c16096c78cdb0e1436b55a3ec874015169668983a33a8e74f05c1dee3445c3da40f12857daacf907c5798abd559c3f1a197803fe020a7d813a8fbf1097a289efb7a088f88971734b845879ecd308fe2383c53d6487c124de15606f668956841afe2afc4d7e90e202fb627e8ecc24e4fb14a3e893757750ab0650a680ec057fd7468e56662d84f41d7dbc617ae31df3f8a60c6834a62a2a2867b409be073123646d55f7d1e21c8e6b48b4a3f8f23f55a96703c80da63b4e09e844e01f7a77e822539cdc685e78944ff49277b418b3876fcf4d45a6579f670144ee3ad19dc768ca2a3d194a27461d97fec581c507c18b5a8e7a9148d
theorem c45 : lev 0x1000031af0c2a2293 9 1953 (full 200 v44) (full 200 v44) v45=true:=by rw [← ShrincsGolfCandidate.Match.Cost.Folded.same]; decide +kernel
end A156.Tilt
end
section
set_option Elab.async false
namespace A156.Tilt
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
open Shp
def J : ℕ → Jn
 | 0=>⟨6,8077,0x10df9f9593fe05da5fcd7af412d2c4100,242215244042429,242215244042454,0xfffffc8ed38586d1,0x100000000017b2270,0x1168e8e69663cedf6,0x155618bf52c41bb02⟩
 | 1=>⟨6,8194,0x139dcc99b74a067006bab825763107914,290468543541627,290468543541652,0xfffffbdf48279d28,0x10000000002213dba,0x11b4003c592e88a60,0x1508537d372dbbbb1⟩
 | 2=>⟨5,7044,0x101df8ce2f1ceff3083a31610d7c2f6cc,228907576257861,228907576257886,0xfffff97e7a942c61,0x10000000002a53cb0,0x11671db460c6f9b57,0x158e4fdc986d3feb0⟩
 | 4=>⟨6,6752,0x139dcc99b74a067006bab825763107914,290468543541627,290468543541652,0xfffffbdf48279d28,0x10000000002213dba,0x108fe2f0892b3b51d,0x13ad4635c262aa58a⟩
 | 5=>⟨6,6752,0x139dcc99b74a067006bab825763107914,290468543541627,290468543541652,0xfffffbdf48279d28,0x10000000002213dba,0x10a1b70af5618126f,0x13c274ad03d3fd972⟩
 | _=>⟨6,6752,0x139dcc99b74a067006bab825763107914,290468543541627,290468543541652,0xfffffbdf48279d28,0x10000000002213dba,0x10b37e9e4fa15e8c1,0x13d794420d736f744⟩
end A156.Tilt
end


