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
  v.toNat%2^120 + v.toNat/2^128 % 2^64 % 160 * 2^120:=by
 rw [project,BitVec.toNat_ofNat]
 apply Nat.mod_eq_of_lt
 have:=Nat.mod_lt v.toNat (show 0 < 2^120 by decide)
 have:=Nat.mod_lt (v.toNat/2^128%2^64) (show 0 < 160 by decide)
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
    refine card_le_card_of_injOn (fun v=>(v.toNat / 2 ^ 120 % 2 ^ 8,v.toNat / 2 ^ 128 % 2 ^ 64 / 160,v.toNat / 2 ^ 192)) (fun v _ => ?_) fun v hv w hw e => ?_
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
theorem fee_s0_0 : fee 5 5514 938651 0x1000000000000001cfee640000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 5 5514 938650 1564238 4077 873 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_0)) _).trans ?_
 norm_num
theorem fee_s0_1 : fee 8 1260 5514 0x10000000000000001839900000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 8 1260 5513 31087 3730 58 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_1)) _).trans ?_
 norm_num
theorem fee_s0_2 : fee 8 639 1260 0x1000000000000000063b010000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 8 639 1259 15580 3384 47 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_2)) _).trans ?_
 norm_num
theorem fee_s0_3 : fee 6 242 639 0x100000000000000000e4c40000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 6 242 638 29589 3334 57 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_3)) _).trans ?_
 norm_num
theorem fee_s0_4 : fee 5 120 242 0x10000000000000000038400000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 5 120 241 32180 3126 58 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_4)) _).trans ?_
 norm_num
theorem fee_s0_5 : fee 4 70 120 0x10000000000000000013240000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 70 119 39628 3065 63 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_5)) _).trans ?_
 norm_num
theorem fee_s0_6 : fee 4 60 70 0x1000000000000000000e100000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 60 69 33496 2826 59 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_6)) _).trans ?_
 norm_num
theorem fee_s0_z60 : fee 0 8 60 0x400000000000000000001:=by
 unfold fee
 rw [no_bits 8 60 (by decide)]
 norm_num
theorem fee_s1_0 : fee 5 5860 1059662 0x400000000000020bfb100000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 5 5860 1059661 1671553 4078 928 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_0)) _).trans ?_
 norm_num
theorem fee_s1_1 : fee 9 1837 5860 0x40000000000000337de90000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 9 1837 5859 20705 3700 51 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_1)) _).trans ?_
 norm_num
theorem fee_s1_2 : fee 7 542 1837 0x40000000000000047b840000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 7 542 1836 30539 3526 57 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_2)) _).trans ?_
 norm_num
theorem fee_s1_3 : fee 6 230 542 0x4000000000000000cea40000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 6 230 541 28740 3252 56 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_3)) _).trans ?_
 norm_num
theorem fee_s1_4 : fee 5 120 230 0x400000000000000038400000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 5 120 229 32507 3094 59 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_4)) _).trans ?_
 norm_num
theorem fee_s1_5 : fee 4 73 120 0x400000000000000014d10000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 73 119 41649 3060 65 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_5)) _).trans ?_
 norm_num
theorem fee_s1_6 : fee 4 63 73 0x40000000000000000f810000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 63 72 35399 2844 61 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_6)) _).trans ?_
 norm_num
theorem fee_s1_7 : fee 3 48 63 0x400000000000000009000000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 3 48 62 54863 3101 73 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_7)) _).trans ?_
 norm_num
theorem fee_s1_z48 : fee 0 8 48 0x400000000000000000001:=by
 unfold fee
 rw [no_bits 8 48 (by decide)]
 norm_num
theorem fee_s1_z63 : fee 0 8 63 0x400000000000000000001:=by
 unfold fee
 rw [no_bits 8 63 (by decide)]
 norm_num
theorem fee_s2_0 : fee 5 6502 1305551 0x40000000000028514a40000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 5 6502 1305550 1835414 4080 1012 50 (checker _ _ _ _ _ _ _ MatchCheck.s2_0)) _).trans ?_
 norm_num
theorem fee_s2_1 : fee 8 1370 6502 0x20000000000001ca3a40000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 8 1370 6501 34908 3734 60 51 (checker _ _ _ _ _ _ _ MatchCheck.s2_1)) _).trans ?_
 norm_num
theorem fee_s2_2 : fee 8 672 1370 0x200000000000006e4000000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 8 672 1369 16981 3359 48 51 (checker _ _ _ _ _ _ _ MatchCheck.s2_2)) _).trans ?_
 norm_num
theorem fee_s2_3 : fee 6 253 672 0x200000000000000fa090000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 6 253 671 32006 3317 58 51 (checker _ _ _ _ _ _ _ MatchCheck.s2_3)) _).trans ?_
 norm_num
theorem fee_s2_4 : fee 5 127 253 0x1000000000000003f010000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 5 127 252 34875 3121 60 52 (checker _ _ _ _ _ _ _ MatchCheck.s2_4)) _).trans ?_
 norm_num
theorem fee_s2_5 : fee 5 101 127 0x20000000000000027d90000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 5 101 126 27369 2813 55 51 (checker _ _ _ _ _ _ _ MatchCheck.s2_5)) _).trans ?_
 norm_num
theorem fee_s2_6 : fee 4 71 101 0x20000000000000013b10000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 71 100 40425 2988 64 51 (checker _ _ _ _ _ _ _ MatchCheck.s2_6)) _).trans ?_
 norm_num
theorem fee_s2_z71 : fee 0 9 71 0x510000000000000000001:=by
 unfold fee
 rw [no_bits 9 71 (by decide)]
 norm_num
theorem fee_s3_0 : fee 16 2574 1 0x6518c40001000000000000000:=by
 unfold fee
 refine (add_le_add_left (Caps.ckRoot_sound 16 2574 0xf623dfc89656ff05 140 (by decide +kernel)) _).trans ?_
 norm_num
theorem fee_s3_1 : fee 6 492 2574 0x3b1900001000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 6 492 2573 70878 3604 83 140 (checker _ _ _ _ _ _ _ MatchCheck.s3_1)) _).trans ?_
 norm_num
theorem fee_s3_2 : fee 5 200 492 0x9c400001000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 5 200 491 59092 3318 76 140 (checker _ _ _ _ _ _ _ MatchCheck.s3_2)) _).trans ?_
 norm_num
theorem fee_s3_3 : fee 3 105 200 0x2b110001000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 3 105 199 119136 3552 111 140 (checker _ _ _ _ _ _ _ MatchCheck.s3_3)) _).trans ?_
 norm_num
theorem fee_s3_4 : fee 3 95 105 0x23410001000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 3 95 104 104861 3428 103 140 (checker _ _ _ _ _ _ _ MatchCheck.s3_4)) _).trans ?_
 norm_num
theorem fee_s3_5 : fee 3 94 95 0x22840001000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 3 94 94 103289 3408 102 140 (checker _ _ _ _ _ _ _ MatchCheck.s3_5)) _).trans ?_
 norm_num
theorem fee_s3_6 : fee 3 94 94 0x22840001000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 3 94 93 103254 3407 102 140 (checker _ _ _ _ _ _ _ MatchCheck.s3_6)) _).trans ?_
 norm_num
theorem fee_s3_z94 : fee 0 11 94 0x790000000000000000001:=by
 unfold fee
 rw [no_bits 11 94 (by decide)]
 norm_num
theorem fee_s4_0 : fee 5 4903 741824 0x800000000000000016ecff10000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 5 4903 741823 1371893 4075 775 33 (checker _ _ _ _ _ _ _ MatchCheck.s4_0)) _).trans ?_
 norm_num
theorem fee_s4_1 : fee 9 1678 4903 0x100000000000000002af6c40000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 9 1678 4902 18329 3702 49 36 (checker _ _ _ _ _ _ _ MatchCheck.s4_1)) _).trans ?_
 norm_num
theorem fee_s4_2 : fee 8 723 1678 0x1000000000000000007f9e90000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 8 723 1677 17401 3489 48 36 (checker _ _ _ _ _ _ _ MatchCheck.s4_2)) _).trans ?_
 norm_num
theorem fee_s4_3 : fee 3 97 723 0x100000000000000000024c10000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 3 97 722 118820 3735 111 36 (checker _ _ _ _ _ _ _ MatchCheck.s4_3)) _).trans ?_
 norm_num
theorem fee_s4_4 : fee 3 49 97 0x100000000000000000009610000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 3 49 96 56964 3240 74 36 (checker _ _ _ _ _ _ _ MatchCheck.s4_4)) _).trans ?_
 norm_num
theorem fee_s4_z49 : fee 0 27 49 0x2d90000000000000000001:=by
 unfold fee
 rw [no_bits 27 49 (by decide)]
 norm_num
theorem fee_s4_z723 : fee 0 27 723 0x2d90000000000000000001:=by
 unfold fee
 rw [no_bits 27 723 (by decide)]
 norm_num
theorem fee_s4_z97 : fee 0 27 97 0x2d90000000000000000001:=by
 unfold fee
 rw [no_bits 27 97 (by decide)]
 norm_num
def s0 : Shp := .tip 8
theorem s0_ok : Priced s0 0:=leaf 8
def s1 : Shp := .join 0 60 s0 s0
theorem s1_ok : Priced s1 0x400000000000000000001 :=
 join s0_ok s0_ok fee_s0_z60 rfl rfl (by decide) (by decide) (by decide)
def s2 : Shp := .join 4 70 s1 s1
theorem s2_ok : Priced s2 0x1000000000000000000e900000000000000000002 :=
 join s1_ok s1_ok fee_s0_6 rfl rfl (by decide) (by decide) (by decide)
def s3 : Shp := .join 4 120 s2 s2
theorem s3_ok : Priced s3 0x30000000000000000030440000000000000000004 :=
 join s2_ok s2_ok fee_s0_5 rfl rfl (by decide) (by decide) (by decide)
def s4 : Shp := .join 5 242 s3 s3
theorem s4_ok : Priced s4 0x70000000000000000098c80000000000000000008 :=
 join s3_ok s3_ok fee_s0_4 rfl rfl (by decide) (by decide) (by decide)
def s5 : Shp := .join 6 639 s4 s4
theorem s5_ok : Priced s5 0xf0000000000000000216540000000000000000010 :=
 join s4_ok s4_ok fee_s0_3 rfl rfl (by decide) (by decide) (by decide)
def s6 : Shp := .join 8 1260 s5 s5
theorem s6_ok : Priced s6 0x1f0000000000000000a67a90000000000000000020 :=
 join s5_ok s5_ok fee_s0_2 rfl rfl (by decide) (by decide) (by decide)
def s7 : Shp := .join 8 5514 s6 s6
theorem s7_ok : Priced s7 0x3f0000000000000002d08e20000000000000000040 :=
 join s6_ok s6_ok fee_s0_1 rfl rfl (by decide) (by decide) (by decide)
def s8 : Shp := .join 5 938651 s7 s7
theorem s8_ok : Priced s8 0x7f0000000000000022a00280000000000000000080 :=
 join s7_ok s7_ok fee_s0_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_0 : shape (Frozen.htShape 0)=s8:=by rfl
theorem price_0 : Priced (shape (Frozen.htShape 0)) 0x7f0000000000000022a00280000000000000000080:=by
 rw [exact_0]
 exact s8_ok
theorem ideal_0 : fail (Frozen.htShape 0) ≤ 1/2^33 :=
 bound price_0 (by norm_num)
def s9 : Shp := .join 0 48 s0 s0
theorem s9_ok : Priced s9 0x400000000000000000001 :=
 join s0_ok s0_ok fee_s1_z48 rfl rfl (by decide) (by decide) (by decide)
def s10 : Shp := .join 3 63 s9 s9
theorem s10_ok : Priced s10 0x400000000000000009800000000000000000002 :=
 join s9_ok s9_ok fee_s1_7 rfl rfl (by decide) (by decide) (by decide)
def s11 : Shp := .join 4 73 s10 s10
theorem s11_ok : Priced s11 0xc00000000000000022810000000000000000004 :=
 join s10_ok s10_ok fee_s1_6 rfl rfl (by decide) (by decide) (by decide)
def s12 : Shp := .join 4 120 s11 s11
theorem s12_ok : Priced s12 0x1c00000000000000059d30000000000000000008 :=
 join s11_ok s11_ok fee_s1_5 rfl rfl (by decide) (by decide) (by decide)
def s13 : Shp := .join 5 230 s12 s12
theorem s13_ok : Priced s13 0x3c000000000000000ebe60000000000000000010 :=
 join s12_ok s12_ok fee_s1_4 rfl rfl (by decide) (by decide) (by decide)
def s14 : Shp := .join 6 542 s13 s13
theorem s14_ok : Priced s14 0x7c000000000000002a6700000000000000000020 :=
 join s13_ok s13_ok fee_s1_3 rfl rfl (by decide) (by decide) (by decide)
def s15 : Shp := .join 7 1837 s14 s14
theorem s15_ok : Priced s15 0xfc000000000000009c8640000000000000000040 :=
 join s14_ok s14_ok fee_s1_2 rfl rfl (by decide) (by decide) (by decide)
def s16 : Shp := .join 9 5860 s15 s15
theorem s16_ok : Priced s16 0x1fc0000000000000470eb10000000000000000080 :=
 join s15_ok s15_ok fee_s1_1 rfl rfl (by decide) (by decide) (by decide)
def s17 : Shp := .join 0 63 s0 s0
theorem s17_ok : Priced s17 0x400000000000000000001 :=
 join s0_ok s0_ok fee_s1_z63 rfl rfl (by decide) (by decide) (by decide)
def s18 : Shp := .join 4 73 s17 s17
theorem s18_ok : Priced s18 0x400000000000000010010000000000000000002 :=
 join s17_ok s17_ok fee_s1_6 rfl rfl (by decide) (by decide) (by decide)
def s19 : Shp := .join 4 120 s18 s18
theorem s19_ok : Priced s19 0xc00000000000000034d30000000000000000004 :=
 join s18_ok s18_ok fee_s1_5 rfl rfl (by decide) (by decide) (by decide)
def s20 : Shp := .join 5 230 s19 s19
theorem s20_ok : Priced s20 0x1c000000000000000a1e60000000000000000008 :=
 join s19_ok s19_ok fee_s1_4 rfl rfl (by decide) (by decide) (by decide)
def s21 : Shp := .join 6 542 s13 s20
theorem s21_ok : Priced s21 0x5c0000000000000025c700000000000000000018 :=
 join s13_ok s20_ok fee_s1_3 rfl rfl (by decide) (by decide) (by decide)
def s22 : Shp := .join 7 1837 s14 s21
theorem s22_ok : Priced s22 0xdc0000000000000097e640000000000000000038 :=
 join s14_ok s21_ok fee_s1_2 rfl rfl (by decide) (by decide) (by decide)
def s23 : Shp := .join 9 5860 s15 s22
theorem s23_ok : Priced s23 0x1dc000000000000046c4b10000000000000000078 :=
 join s15_ok s22_ok fee_s1_1 rfl rfl (by decide) (by decide) (by decide)
def s24 : Shp := .join 5 1059662 s16 s23
theorem s24_ok : Priced s24 0x3dc000000000000299ce7200000000000000000f8 :=
 join s16_ok s23_ok fee_s1_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_1 : shape (Frozen.htShape 1)=s24:=by rfl
theorem price_1 : Priced (shape (Frozen.htShape 1)) 0x3dc000000000000299ce7200000000000000000f8:=by
 rw [exact_1]
 exact s24_ok
theorem ideal_1 : fail (Frozen.htShape 1) ≤ 1/2^38 :=
 bound price_1 (by norm_num)
def s68 : Shp := .tip 9
theorem s68_ok : Priced s68 0:=leaf 9
def s25 : Shp := .join 0 71 s68 s68
theorem s25_ok : Priced s25 0x510000000000000000001 :=
 join s68_ok s68_ok fee_s2_z71 rfl rfl (by decide) (by decide) (by decide)
def s26 : Shp := .join 4 101 s25 s25
theorem s26_ok : Priced s26 0x20000000000000014530000000000000000002 :=
 join s25_ok s25_ok fee_s2_6 rfl rfl (by decide) (by decide) (by decide)
def s27 : Shp := .join 5 127 s26 s26
theorem s27_ok : Priced s27 0x600000000000000507f0000000000000000004 :=
 join s26_ok s26_ok fee_s2_5 rfl rfl (by decide) (by decide) (by decide)
def s28 : Shp := .join 5 253 s27 s27
theorem s28_ok : Priced s28 0xd00000000000000dfff0000000000000000008 :=
 join s27_ok s27_ok fee_s2_4 rfl rfl (by decide) (by decide) (by decide)
def s29 : Shp := .join 6 672 s28 s28
theorem s29_ok : Priced s29 0x1c00000000000002ba070000000000000000010 :=
 join s28_ok s28_ok fee_s2_3 rfl rfl (by decide) (by decide) (by decide)
def s30 : Shp := .join 8 1370 s29 s29
theorem s30_ok : Priced s30 0x3a0000000000000c580e0000000000000000020 :=
 join s29_ok s29_ok fee_s2_2 rfl rfl (by decide) (by decide) (by decide)
def s31 : Shp := .join 8 6502 s30 s30
theorem s31_ok : Priced s31 0x760000000000003553c00000000000000000040 :=
 join s30_ok s30_ok fee_s2_1 rfl rfl (by decide) (by decide) (by decide)
def s32 : Shp := .join 5 1305551 s31 s31
theorem s32_ok : Priced s32 0xf0000000000002efbc240000000000000000080 :=
 join s31_ok s31_ok fee_s2_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_2 : shape (Frozen.htShape 2)=s32:=by rfl
theorem price_2 : Priced (shape (Frozen.htShape 2)) 0xf0000000000002efbc240000000000000000080:=by
 rw [exact_2]
 exact s32_ok
theorem ideal_2 : fail (Frozen.htShape 2) ≤ 1/2^44 :=
 bound price_2 (by norm_num)
def s33 : Shp := .tip 11
theorem s33_ok : Priced s33 0:=leaf 11
def s34 : Shp := .join 0 94 s33 s33
theorem s34_ok : Priced s34 0x790000000000000000001 :=
 join s33_ok s33_ok fee_s3_z94 rfl rfl (by decide) (by decide) (by decide)
def s35 : Shp := .join 3 94 s34 s34
theorem s35_ok : Priced s35 0x23760001000000000000002 :=
 join s34_ok s34_ok fee_s3_6 rfl rfl (by decide) (by decide) (by decide)
def s36 : Shp := .join 3 95 s35 s35
theorem s36_ok : Priced s36 0x69700003000000000000004 :=
 join s35_ok s35_ok fee_s3_5 rfl rfl (by decide) (by decide) (by decide)
def s37 : Shp := .join 3 105 s36 s36
theorem s37_ok : Priced s37 0xf6210007000000000000008 :=
 join s36_ok s36_ok fee_s3_4 rfl rfl (by decide) (by decide) (by decide)
def s38 : Shp := .join 3 200 s37 s37
theorem s38_ok : Priced s38 0x21753000f000000000000010 :=
 join s37_ok s37_ok fee_s3_3 rfl rfl (by decide) (by decide) (by decide)
def s39 : Shp := .join 5 492 s38 s38
theorem s39_ok : Priced s39 0x4cae6001f000000000000020 :=
 join s38_ok s38_ok fee_s3_2 rfl rfl (by decide) (by decide) (by decide)
def s40 : Shp := .join 6 2574 s39 s39
theorem s40_ok : Priced s40 0xd475c003f000000000000040 :=
 join s39_ok s39_ok fee_s3_1 rfl rfl (by decide) (by decide) (by decide)
def s41 : Shp := .join 0 94 s33 s33
theorem s41_ok : Priced s41 0x790000000000000000001 :=
 join s33_ok s33_ok fee_s3_z94 rfl rfl (by decide) (by decide) (by decide)
def s42 : Shp := .join 3 95 s35 s41
theorem s42_ok : Priced s42 0x46730002000000000000003 :=
 join s35_ok s41_ok fee_s3_5 rfl rfl (by decide) (by decide) (by decide)
def s43 : Shp := .join 3 105 s36 s42
theorem s43_ok : Priced s43 0xd3240006000000000000007 :=
 join s36_ok s42_ok fee_s3_4 rfl rfl (by decide) (by decide) (by decide)
def s44 : Shp := .join 3 200 s37 s43
theorem s44_ok : Priced s44 0x1f456000e00000000000000f :=
 join s37_ok s43_ok fee_s3_3 rfl rfl (by decide) (by decide) (by decide)
def s45 : Shp := .join 3 95 s41 s41
theorem s45_ok : Priced s45 0x23760001000000000000002 :=
 join s41_ok s41_ok fee_s3_5 rfl rfl (by decide) (by decide) (by decide)
def s46 : Shp := .join 3 105 s45 s45
theorem s46_ok : Priced s46 0x6a2d0003000000000000004 :=
 join s45_ok s45_ok fee_s3_4 rfl rfl (by decide) (by decide) (by decide)
def s47 : Shp := .join 3 200 s46 s46
theorem s47_ok : Priced s47 0xff6b0007000000000000008 :=
 join s46_ok s46_ok fee_s3_3 rfl rfl (by decide) (by decide) (by decide)
def s48 : Shp := .join 5 492 s44 s47
theorem s48_ok : Priced s48 0x390010016000000000000017 :=
 join s44_ok s47_ok fee_s3_2 rfl rfl (by decide) (by decide) (by decide)
def s49 : Shp := .join 5 492 s47 s47
theorem s49_ok : Priced s49 0x29b16000f000000000000010 :=
 join s47_ok s47_ok fee_s3_2 rfl rfl (by decide) (by decide) (by decide)
def s50 : Shp := .join 6 2574 s48 s49
theorem s50_ok : Priced s50 0x9dca70026000000000000027 :=
 join s48_ok s49_ok fee_s3_1 rfl rfl (by decide) (by decide) (by decide)
def s51 : Shp := .join 16 1 s40 s50
theorem s51_ok : Priced s51 0x7c3cc70066000000000000067 :=
 join s40_ok s50_ok fee_s3_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_3 : shape (Frozen.htShape 3)=s51:=by rfl
theorem price_3 : Priced (shape (Frozen.htShape 3)) 0x7c3cc70066000000000000067:=by
 rw [exact_3]
 exact s51_ok
def s52 : Shp := .tip 27
theorem s52_ok : Priced s52 0:=leaf 27
def s53 : Shp := .join 0 723 s52 s52
theorem s53_ok : Priced s53 0x2d90000000000000000001 :=
 join s52_ok s52_ok fee_s4_z723 rfl rfl (by decide) (by decide) (by decide)
def s54 : Shp := .join 8 1678 s53 s53
theorem s54_ok : Priced s54 0x1000000000000000007ff9b0000000000000000002 :=
 join s53_ok s53_ok fee_s4_2 rfl rfl (by decide) (by decide) (by decide)
def s55 : Shp := .join 9 4903 s54 s54
theorem s55_ok : Priced s55 0x300000000000000003af5fa0000000000000000004 :=
 join s54_ok s54_ok fee_s4_1 rfl rfl (by decide) (by decide) (by decide)
def s56 : Shp := .join 5 741824 s55 s55
theorem s56_ok : Priced s56 0xe0000000000000001e4bbe50000000000000000008 :=
 join s55_ok s55_ok fee_s4_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_4 : shape (Frozen.ownerShape 4)=s56:=by rfl
theorem price_4 : Priced (shape (Frozen.ownerShape 4)) 0xe0000000000000001e4bbe50000000000000000008:=by
 rw [exact_4]
 exact s56_ok
theorem ideal_4 : fail (Frozen.ownerShape 4) ≤ 1/2^32 :=
 bound price_4 (by norm_num)
def s57 : Shp := .join 0 97 s52 s52
theorem s57_ok : Priced s57 0x2d90000000000000000001 :=
 join s52_ok s52_ok fee_s4_z97 rfl rfl (by decide) (by decide) (by decide)
def s58 : Shp := .join 3 723 s57 s57
theorem s58_ok : Priced s58 0x10000000000000000002a730000000000000000002 :=
 join s57_ok s57_ok fee_s4_3 rfl rfl (by decide) (by decide) (by decide)
def s59 : Shp := .join 8 1678 s58 s58
theorem s59_ok : Priced s59 0x30000000000000000084ecf0000000000000000004 :=
 join s58_ok s58_ok fee_s4_2 rfl rfl (by decide) (by decide) (by decide)
def s60 : Shp := .join 9 4903 s59 s59
theorem s60_ok : Priced s60 0x700000000000000003b94620000000000000000008 :=
 join s59_ok s59_ok fee_s4_1 rfl rfl (by decide) (by decide) (by decide)
def s61 : Shp := .join 5 741824 s60 s60
theorem s61_ok : Priced s61 0x160000000000000001e5f8b50000000000000000010 :=
 join s60_ok s60_ok fee_s4_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_5 : shape (Frozen.ownerShape 5)=s61:=by rfl
theorem price_5 : Priced (shape (Frozen.ownerShape 5)) 0x160000000000000001e5f8b50000000000000000010:=by
 rw [exact_5]
 exact s61_ok
theorem ideal_5 : fail (Frozen.ownerShape 5) ≤ 1/2^31 :=
 bound price_5 (by norm_num)
def s62 : Shp := .join 0 49 s52 s52
theorem s62_ok : Priced s62 0x2d90000000000000000001 :=
 join s52_ok s52_ok fee_s4_z49 rfl rfl (by decide) (by decide) (by decide)
def s63 : Shp := .join 3 97 s62 s62
theorem s63_ok : Priced s63 0x10000000000000000000f130000000000000000002 :=
 join s62_ok s62_ok fee_s4_4 rfl rfl (by decide) (by decide) (by decide)
def s64 : Shp := .join 3 723 s63 s63
theorem s64_ok : Priced s64 0x300000000000000000042e70000000000000000004 :=
 join s63_ok s63_ok fee_s4_3 rfl rfl (by decide) (by decide) (by decide)
def s65 : Shp := .join 8 1678 s64 s64
theorem s65_ok : Priced s65 0x70000000000000000087fb70000000000000000008 :=
 join s64_ok s64_ok fee_s4_2 rfl rfl (by decide) (by decide) (by decide)
def s66 : Shp := .join 9 4903 s65 s65
theorem s66_ok : Priced s66 0xf00000000000000003bf6320000000000000000010 :=
 join s65_ok s65_ok fee_s4_1 rfl rfl (by decide) (by decide) (by decide)
def s67 : Shp := .join 5 741824 s66 s66
theorem s67_ok : Priced s67 0x260000000000000001e6bc550000000000000000020 :=
 join s66_ok s66_ok fee_s4_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_6 : shape (Frozen.ownerShape 6)=s67:=by rfl
theorem price_6 : Priced (shape (Frozen.ownerShape 6)) 0x260000000000000001e6bc550000000000000000020:=by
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
theorem excess_0 : excess (shape (Frozen.htShape 0))=0x8a800a00000000000000000034df8aaa1639400:=by
 rw [exact_0]
 decide +kernel
theorem joint_0 (A : Scan (project 120) residue) :
  pr (fun o : Shp.Orc Node Answer (shape (Frozen.htShape 0)) => ¬ Ready A (shape (Frozen.htShape 0)) o) ≤ 1/2^33 :=
 ready_dyadic A price_0 excess_0 (by norm_num)
theorem excess_1 : excess (shape (Frozen.htShape 1))=0xa6739c800000000000000000445898e6cea4200:=by
 rw [exact_1]
 decide +kernel
theorem joint_1 (A : Scan (project 120) residue) :
  pr (fun o : Shp.Orc Node Answer (shape (Frozen.htShape 1)) => ¬ Ready A (shape (Frozen.htShape 1)) o) ≤ 1/2^38 :=
 ready_dyadic A price_1 excess_1 (by norm_num)
theorem excess_2 : excess (shape (Frozen.htShape 2))=0xbbef09000000000000000000660b11a82b4a800:=by
 rw [exact_2]
 decide +kernel
theorem joint_2 (A : Scan (project 120) residue) :
  pr (fun o : Shp.Orc Node Answer (shape (Frozen.htShape 2)) => ¬ Ready A (shape (Frozen.htShape 2)) o) ≤ 1/2^44 :=
 ready_dyadic A price_2 excess_2 (by norm_num)
theorem excess_4 : excess (shape (Frozen.ownerShape 4))=0x792ef940000000000000000021d01857364cd00:=by
 rw [exact_4]
 decide +kernel
theorem joint_4 (A : Scan (project 120) residue) :
  pr (fun o : Shp.Orc Node Answer (shape (Frozen.ownerShape 4)) => ¬ Ready A (shape (Frozen.ownerShape 4)) o) ≤ 1/2^32 :=
 ready_dyadic A price_4 excess_4 (by norm_num)
theorem excess_5 : excess (shape (Frozen.ownerShape 5))=0x797e2d40000000000000000021d01afeb105d00:=by
 rw [exact_5]
 decide +kernel
theorem joint_5 (A : Scan (project 120) residue) :
  pr (fun o : Shp.Orc Node Answer (shape (Frozen.ownerShape 5)) => ¬ Ready A (shape (Frozen.ownerShape 5)) o) ≤ 1/2^31 :=
 ready_dyadic A price_5 excess_5 (by norm_num)
theorem excess_6 : excess (shape (Frozen.ownerShape 6))=0x79af1540000000000000000021d01b5ec3b7d00:=by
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
def v43:List ℕ:=dS4 0x10000635e2202d747 46 70368744177663 540 0xc6c42d056178000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b1019c7cb400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c3dfde8b9c00000000000000000000000000000000000000000000000000000000000000000000000000000000c6c3b94b2bec00000000000000000000000000000000000000000000000000000000000000000000000000000000c6c392b7d3b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c36c2482f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c3459139b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c31efdf7f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b0be1aaf6b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c2d1d78ae400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b0aad117e50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c284b13bc40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c25e1e1f740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c2378b0a9800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c210f7fd400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b07a993dd8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c1c3d1f900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c19d3f0218000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c176ac12b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b054064ab10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c129864a500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c102f371600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c0dc609fec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b02d73757c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c08f3b137000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c068a8587000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c04215a4ec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b006e0be39000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bff4f05454000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bfce5db748000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bfa7cb21b400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031afe04e24e70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bf5aa60d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bf34138de40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bf0d811640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031afb9bba98800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bec05c3d7400000000000000000000000000000000000000000000000000000000000000000000000000000000c6be99c9dc4800000000000000000000000000000000000000000000000000000000000000000000000000000000c6be7337829c0000000000000000000000000000000000000000000000000000000000000000000031af93294c19000000000000000000000000000000000000000000000000000000000000000000000c6be2612e5b0000000000000000000000000000000000000000000000000000000000c6bdff80a270000000000000000000000000000000000000000000000000000000000c6bdd8ee66b400000000000000000000000000000000000000000000031af6c970c9c0000000000000000000000000000000000000000000000c6bd8bca05ac0000000000000000000000000000000000c6bd6537e0600000000000000000000000000000000000c6bd3ea5c294000000000000000000000031af4604eb1100000000000000000000000c6bcf1819d7000000000000c6bccaef961400000000000c6bca45d963f1af1f72e777
theorem c43 : lev 0x1000031af0c2a2293 0 27 t0 t0 v43=true:=by rw [← ShrincsGolfCandidate.Match.Cost.Folded.same]; decide +kernel
def v44:List ℕ:=dS4 0x1000b17f99a575ddd 51 2251799813685247 728 0x13952ace3ef7c278b35581bbac4eff5f617ee789dff164c58f113cb2ec3c129228d80176b38f45490d6a8fe648ab998320837b153383f07acee2a9cd56551ddc49ed7e369425092b515329bff1238d7bbc5c1624496f4e8a128485cc56a308f093618bd298d91252f7fc7ba0223c6e71b43de04868650d8b988906bca335d15120b4f55e5e9024b8b434848784c19a985a6cf89b6651fa8bc5138972f43427826ed58640a5544d3f8d2f16550974a524bccbd130bacfed432225dfc7d306d744b68a0e00dee89703e7f241ea1332a1acef17425f12541213544b55df5a98df893c08f4cfd5012c8a2fff425c25c655b6478b442e7442f92320896008de37c6116416dc53d7022d53c41d89cc456e989917a9089b97af86ff6111b654a8bba221679faaba50043b41e9b2e1b886e95b7ebf3510ca48b463fb22202f9e62231c4458aed2770d0872b132d018f10d1f6792ce46218245255a298418993ed02538867dd7664dce113b2f6c500b2238807e0ce4044860c473039309153246d974c121747f272c7c23f7e31c626dc475ccbaac13288aeb11dc2ed811a9d1034aa1a232d2619847b84613c5a1c3d888e21f493a6a311ca9e3c99bc0233ddde04799c461241271e6388bb45db3b26e0e2d9e8956e381d3e77ecf201c3be3b49e9ac707b58e0ec5fdd0fad97a93a2e41f923004f10683f356f3a48a287db72fca51ba0f9c00c9c65981f0bdf71463583c2a496d8d7887b26be3e595f0f55215b902241e87416696bc03d192a78cf4987c8a4a00f6ab0f7316756906a1eb16aca132543d047c01b070079d35ebe34ca0eced2f980bc61e84e0383dc203e377e2313898802c89306869106043617c04e2101de485a6984214b7e001d08837fa627912e105439cd349001fa3626cc4f8c40b3e14be949880c6be2b5be3100344686663e1ff547ae5f824402b1c27a3898827b8515a73c101ce8bcc5c22200c8dc07a0243e06a602353d080401b3b87d70d15a04cd7b921ad4bfe53b2f4369bf37deb9b86e3fb595b56a0dd13a6a60e7e1b941edb97c5c36e6b5caaa1b86d2cb387bc550d1e1e764bbf41b1fb0a50775035f6f2bfc77806b775949d3cc0d6332f84a2341ab47f691526c3580266bb9db06d07365b7b710d8ac71cebe921ae2195170d20337171f0c39186b46247bffb00d638eed9ba601b2f3b358660437dbb6af89e8071f4330e93040e6696cb7d9c41ce5ae91c6ee439aeee44b4bc872ce7c9c131b0dcb81be333a41c861cc1a7ff038b033ba1b99870c4fba2b4b10e0915566bb741bfa06320a6e037dbb528dcb2870d62c3cdf320e43019952e3c1b1db510c3b2c38758efeff948706e0a7e501d0e064e0f897a01c3ba6633c7d03a0b8fe05754076cca09ef3430f1187092257c1e48a9c0ebe2c3a52ee07856b078f967fb24590f072b26742f41ddbb8dbe9b682c7fd287cf30058baec580b690b0ef82dbd0ec1609bdeccb9402bf79b14d5cf857eb484205530a64466cc8cb21690eafb52f2c2d02654bf28005959d53942cb0b19b6931d28c161970c3b54502c2cf1fef17d0582b517862400b170ea3ad3c616ae218c509a42e64badb19108597a3fd5d9a90bf16c069fb8017f0853b8f3502fe96c18e7ec05f7550e275eb0bdf042259e64179b9b04ad26c2f04e8a7212d05da3415154c30ba75101c7bde1737e366d2cb42b9cf9843fdd85d354b5fbb480b9e09eb6040e17452cf5d02e82f5ffcac6fd685e4b2fe5678a0bb6929fef0ba175028cb1402c2e91611ba9a685ebbbcdea93c0b82ce262297018c870bd7f7943216ead38a5506489f81904180c8ebd3c413981906a6e95adc431cc9351dcc90630c0aef00870c50e8fccc9141889c3bf4becc2e4b42696fde0621e7f781e3d0c37a6268beb2185c79876a384309c8e8ca63e862231ea93d500c6cbb83ad85218a204998e1c430fefa9f801685cbed25fd0430c6b55b574afe196a45a8c516833c9680c119a068cdb261ba980d2b6e8bdcf941a5837f7dfa603486e560ee150688d1dca009f0c5be7a25a3b211647960a0c24229a9dd2ad9584506a9b1b9b2089a6c5783d4a11231242e0e4c22349d737a9004458c4d5c0e4088499a6244e411036bc9640d8220b6d16cf5b0448ef259472807cbf24a9a104119046da6cc8822d5cdf160ad8454a0f62109608a397aca56ec1134bf2f718d822a66a61040e0468bd959684a08f2604819b8412240bce3b24824a4a7aaed15849a090659e44087e49f29233812a8bc5c679dc252cb2d5dd6884a46556f0efc093b91861f30c12612adba735c24a89b2896e4848e7616ca5080916f35ce6394121e282e54f48241326da82020482d8c83b0f60814d0d86f3c01228f21b9cd60243dcc6015eb04832314c1e7809123052d6368126b18619544c24d47d856f9b849361dc4f1410916fedf74a8a1237881b8fba824d6633d7fad84b0bfc17a7ef08b90a2066ab2136a85d10f118271cb9a17b8f04e485ad0715909cf21fda8f62138b720012ea827027590ce9904daa724b060b09aad854bfe7a1343e2ca3d7d022c6c5cc311c84d6887c5bd00099bf291638dc1331af1d1fd1c262bbc1617f184c4989a370f3097fd990cd8ce12fe7292f652425e6330b9bad84d1118608e1a09b43e66e177011a78acaf2bd026c3188c960084d4fb0f16c5909c5b07043ca213e4c18806464285e88041a5d051a2858e4f100a4546627a754149cdb1b1768c293663bd14ce84b34d4c844190a5d5cf42ffb014a35fc5eb74428ffd110dc33051b8162eeedb0a2601104fa2a1443beeba2278284f413f0a850508bef8e1e4808f4b978473481456d04fbfd7c28883988d106850d0c43c38350a45619cac9b2149d17639d4fc290322e252b88522f2d55cd6c0a75b853d443c13515fcecc1f02b8bed4c2519057b5c2f453160af846e7fe9dc0af9c251c30f815f2fb8b6a5482bccc096cc5c05760eb190e360ae3fb596022415c0dd73f96c02b752c0a5f9c056a4f699ac360acc38720a6f015879e2a4f2302af8809a2949043dec06460e80ae28234a4cd815af909ef68c82b377319234c056225e06e1860ac4c926a2ecc157c03ddcc3c02adc371aa0c50558603233de80aaaeb071267415518b06cd7982aa908c257c005530733833680aa25061c83a0153e49dc4a6982a7e1f029139056496da2f1d80916974c8adac160ae7af9a8682bd6e6e0ef3605740de9ee52e0ae41bb8a4d4c15ebca32102302c457648db360594ceb0ea4f40b401ca3f532416a8649c9c4882d9360947a0d05bae3fad04500b8486c05bc401715fe5f22b302e3a06dde0b105c7a06664ed4099f4f875e688176306193c2a82ec0e997c62805d3b4751d7ec0b9d8012fcd8817272782e20482e26bd806aa105c0041305d1a0b76a660468c016ea5047a20402db305c8799805b27094c02a60b5db887f0df816ae3f3d77de02d44d521dc0b04557501806a60b83d553b52bc16f827ee340e82dcd35c1ae7a05b5d8ed289dc0b64fd71241b016be8794e42702d68e5f2c51d05aade8547ece0b577639925d416fbcb700e3a82e709353e9dd05cce202613a00b9c616441f0c17635d84094802f32b505ca2404df0f3c17fda0c2d6cbd65e541882c9ad34288313448c445c5062aadb048d660c5a1a34f112c18b773f3952383169c6e35c4f062b714ef0a860c515b43cd6981894af5e90cf83113bf29b476061f877b36c520c36492e65944142efa6b877e83150b5ed89540623831a769580c3b0926cb5981860151db33383098c2d965e6060ea433ba76e0c1555849218c181d893cbb9383031c488350b06039159f46f40c0285b076f3017fd7c3aa42802711b15539ee0616a4fd224160c25b2dd1aa60183ee094bd25830b1efb505ac0628a98da08640c643ab1f83f818bf00708e6a031c6fe4a7f130647e93e7b7a40cadf074a4b441993d1ead1c803381073d8bf8067903feb2dec0ad071e90b3b81a78484a3a45834eb821e2d49069b55317dc420d303f2a383741a5001b2271b8347aae6c24e9068a46752fa4e0d0a3ea42860819ffd0d571a1033d7f12b0cb106763f1d5505a0a885c11672241a2c8439be7e834219addedf0067e1253391740cf1897e77ea019d094b857ca03381d8d8beec066ce28bd4cc60cd448e0c2dec199f7a5fa1c503330dd3f49040664bb50326240abd132006c9c19ff1e7332a5834d9e267497706bc6bbb6b11e0d92fda9be9941b59318bfb040370f340170b906eb7faccc0980de58ecf31dd41bde25f87448037cfc5cdaf5e05d8caad0bba80e2d8666774481c41606d15bc0384bed07ddea07026170ef9220df6ac986bcb81bd1d0c1f6b58376fbb7ba7be06e7e194e68b00dc4b84af13901b755f589c9b02acd5a07c38a06fe0d37529c80deb52860aad81bb9e2bdf3380374396562f5a06e35cb8b7bbe0dbe6c339bef41b6f27bb32a2036c8f6690d8e06d704114a5f60dab0c43d819817e7961f4ef7039def783eb0307496366606c40ead4c96afcb41d89d1614e2803b5ea67fcf83077270d7f0a0c0eec3a20222241ddcb02f5e9e8328cb7ffcfb207941729420b60f16a797c4d741e09b14cf40b83bdc7bea3a550773c8db814b80ed7cc692a2981d9244ee462983aefb6866fa00758043298c500bb5401d7cefc1de7396c373a03b814935eb3807694760896580ec946f7f96e81d7ccd96d9b083ad5e6f07b6b07573ad1d284a0eaf562a242141da3d642614b034055896183407f6d9aecc3c01001e181425e8201a7bc0b19b0404d7e5f7e3c0809d9182a7aa100edc9444b58200c2dddd64b0400941c0dfe506c8827801094102f3bbbbb004202a00b6e39783ff26364fa6407f419a392e900fdd09009ee5c1f97970ba67a03ef32840250206682ab7620a4100107e8a00181fe7808d89d403f8bea468c1807e9e3862a4900fc72e5361bfc1f7a9e5ed74b83f5f0ecec91206f4ef46bfc9210f1141c0e304224540809dd4044d3aeb4879a08a1728502d781142a04d863882277bf548a6b844cb9ebafc2b07743526a7a221169a0f5d3c782294c4de4ba4044c4ab59239b0890d1b582d4a110995bca28a821e801294e46043a5d59a0eeb06f09306a91a2113a8db3fe710223d631513898445fe13088d90882e6839577a1104c9b2fc85c2286b65be58204637b8a922de07e5559e1ee2012b55b14ac6f02585a0b4d46c04ad09468e8a509532eabeaeca129b5360ea1282100a615fca284ad4de780696094cfca5190be1275241ab855824bf206ef9fd04930986aa692091935709bd060fa6225a2c6f424f98667d60d049838f85ae57092ca18518e821243ddf205e2424c3abefc03c842a59f7c580309a840a128c4a13e97f96415b02837724bd79b0508927a49a160a092766084401403b5f373bac2442ebe2818b8507185ea88810a01544b5e6d813dae1dcccfc0279c661579a284eb4476886d2089ee6b6bfe8a13f161827cbc427c7a141463504f20c2b0aa7f09fbdf8b3dfc812b7801b07b9429e4cc7bc2908548aaf4be2060add551df380415d7849e1c650284545ed33e3857a7b8cc75520ae07781afd84159cb20875a042aea6193bd7904e08080bc37f0acae1f64d518157cac20fe5602ac861fc7b708553c16a59c3309db8384e7f8215ff5d886ae042ccfdeb653e885b0dfb972a710b9e4be87f2ec160bd772a163c2fb6ca44ef8505eb04d87dee60bc0e57fa9eb01764017fc90c82b79d9a9d72985da3db98996a0ba776118bc28173a81a4b74fc2b7591332e0885f7980c19a800c2ea1905810618c4e707f45482fbd8e157287066bc428d67880cf69c46df9d819b626b5f9f1430dbb8d0b8a98665b816cc2170cb5dbc4a9728194d3c90f6cc830026adbaf90865f2e1cd4f110cfaa043bb5aa1a91ad0d6bf343425d649584906e36209fee8e0e16d1ab5da621b1280ae602a838577fe2e6e786fd2dfa9c08f0de60fb373fcc1abe1d3bb310837dfec7adbc48723f17ae16000e185ad967e021df8b98995c483c6a08d5fa11877a65bc677520f8be3b3bc7621ec9d031242bc3bedf3bb851f87a4a10fa0c6d0efaf8c863dd61f9fa1498f06c40d9cb77753b8800cf418230010bbc616439de222390ccaacb0430c7625d067887dacee43e7010a28c66260f822d6e37c5c91847aa1b451b0c88fdd743dd29e127a666b660cc24e011bab96e04be242c1d2fd895663997f6a81316e8931cba8273682369c3045131bb2da3868a3476a250dfd14c51e084136029e3d075fbdcc55be224f64b18b0dffac24a2e16d169c308ac22df6a6118b5e45c7a81e524118bfa2b7b4dd9e18af653baac143377a238d1d286840c2536e460d331c2042a1d1c0214e1dc4143a6a44d9c56c876f2bfadc4e80f245cceb3b382088d6e92e5904416c903ad7a88c43c911bf3312f3b6d9e5d4a27f74a38c264e5547d298e8014ba021b73f34c99ca580f3fad939b2edf408ce0879e3538acc4d574660ded8434b03327d6af09
theorem c44 : lev 0x1000031af0c2a2293 8 723 (full 200 v43) (full 200 v43) v44=true:=by rw [← ShrincsGolfCandidate.Match.Cost.Folded.same]; decide +kernel
def v45:List ℕ:=dS4 0x1005e84c246fe1d33 53 9007199254740991 951 0x8b5bc0d6160a046ad05a344c2a22bb136f5ed0b11ceaaefcf8fb8849f83e64a0784493178aad6f6215fb48f2acf511287c21ca085886fa60ee508c0447f6e3d3861c221ae2aacaa3f110d9df3f34c8089d6be8f7bf984108d75485178214d1503c6cf3104313c9669df086310114b988c4119980730e1021cf29fe323d31073b7c27b428888438a8bbdc3042c9d13e3aa0c20c4ffc38b7761022dcbd3671a0841b816adc50841486ff8b4b4e2125cc8b917131079ed9ad54bf0851ca24aa303042620565268f62139f73d762e00fe34f1626cc507ee300c3ec12c3fc59f8ac64421fc2fef1f49d81000d1fd509ea07fa86ed6171b4404f89bfb21ca20033b6129b13102e43f661342080abd9711221c3ded8ca50a0101ec242e6ef6fc0f7745cca517607bce029ee5d643e14feadd02bc1f124739694ed0f87a4d797a7907cfd111c712243e5e7c3469a101f772c72caec80feb8c6d763e10782b5c56b4f943cf9e0550ae9a1e545dffe12750f523a04e781607ac16d28849843dff56bf8e0641ec4c7441b50c0f93ccec2d83f87b6064a21daac3ea4570848f481f30b41bb78410ec8aec054f0307674f9a0fc4303b03aa5ed75441dc091fdf46dc0ec641bff12cb07788068bb2b403b20569b897821dfb59e9920d80ee2b023ab52f0789ad15a627bc3c0612e2c73cc1e490157d24fe0e3e1b24718408722710766d3bc391a7e940fcca1c9dd0f22ea630e685659a571c0729e172c07b9839cbacc8ade861caf2ff18f31b0e8495e96880e073637783e57103a8a81cdfdf3a1d095117599730ddf412dbba3306e780432ab9a4381973ad847361be6f672db9690e28f55fc19e98708b48e250fbc3913084f7c8e81c5061c64538c0e4d6e3b7220e871d5fcc8d48b439a5900d2a4801c843362d6eaf0e6d396936e06072621b3022c483612ae2eb09801aca0ec6c57020d85eaa00b2c686ba262e6030f0367c05aa9656e1b04a27e7b9160db2fcf77c88d06cbafa246b840371d94c2c687e1b516bbd2c18e0dd689943bfc906d4408b5ba39c379c0a697363a1b8b94fbcb7d20d01eade0621c068118142eb45c3402f92216cd81a1d97e3281010cfd6409390eb068fe4846a0e5834009444ec8601a80182f06a9d0d50159f61c92869ee50beb5a8835f82f7553c261a9c2d7d7f1220da04dc55179f06be181a5122a83637676f37ce41942cc34137b20c9344090b225065d004b9086b03251337fafc86199001876df550c8fb03633e5a866aaf9938f844325d79dae8dfc19a175190853b0caf10ea1ace686728ab1f262f8333889e4374ba19b42c1d1bc190cf10d6d5c504066ed07e669ddc344b587a7a45019c64633ba85f0c02c8f452b9d05ecffa1a04ac8308c0072c03a817c550dd583000c2fbf1a4b6f985f700bdf2d1dc30d2244829ddc17ecc3253a6da0c3b7adb65dcd85fb6e996d16783138b0e7cc894185b7d8839d510c62d9531c121862b84b784deb431da1237cd21619091528f3c0c0c8e16d07c8d386574338650fec2da6adf529ee2173f06611442a0b98e1159520a05d4cfc33bc0842eb8ad30210d4175c9d8773b560bba539c9216285d7d01dbf45182f257b1b29dea1746d90dfea330bdc696cdcd1b05e13e68afcc4c2fa5962cd21521794ead28c7880bf359b03d74f05ea79af048a44300978ad6bbc217981bad1c0df0c1820e7c81dc05fe844545fdb02bcb9aa2f929a158fe5fbc92c20b0acac2e10e985656f70f51e842c44a95b525e215a696e02be820b12d433613d305799e4f59eeb82cafa7c162766166cdf71ab1d70b2eca707e40005aaae7c3ea87c2ce0bab916dae16d8bee1e32ea0b4cbf8995c9205b36409bd582c2e1f4dcbf98e0170244a909e550ba082a17b68905c3bf835214e42eb187e04d6861745b3b2120ff0b9f21da0828f053598c48d04c428e35d57bbdb814fa178a050e70a5daf319e3a705440592c1d9f429a96e4f2cd601517acb7a29bb0a78e26532f5585460ac6cd09a82a2f35db6fab014dd7e5993a7a0aa6e40176456854ba2f558ae082ae985a6d6b70153d650f80c530ac8830369d668555a4062e7b402b197d89e1596157773c26068f0aa49339c68db856cae2eb727e42b2f15b51d7ae15df58a8dbf0c0ad6555d04d060583b69c5ce7b0264dc5e47490e13724e0e4bb2b09a7a0a45c2f384d964dcd04ee0270b3ed3ff7e613d540648748f09d5b062a693f84fe53c3c55fc0279b0733fec8e141937d078cb509f3caea35d3c850a410f081c8c27653764a88e614467819d5c500a0e1335f66aa051633e47003e0286ef7a0db784146754cbdbb9d0a2951d405b72851c0f6ee8736028d6750420594142a7de3362ac0a487f9110e148522ef207d6ff8295d96310116a1498d7f26509d0a682c90d2d55052a9029764fb423dac82ca62e611c4dec6782fe08cb006b1d8ad047c951f38c6a023de56a0d48ca1217855fac55f08fa5be5b5c7f848e1aef04f5f823fcbf247edbe1256c24d26e68090d8073ffc7404996773ed678c23d874236cf4a128fc70790627093d13e31767e84aaaa8cad2ec8255ef8f0f7c8812c652997de0e09714ca04c3c984b56d595d2ef02615f699b5aec1297dc6aca676099ec89f4853784c2e4afe2113426c1db52a8d7e1323044c2371e09c88613dd1fc84dce4f937c6e027824a0167778138cdfaf472c909b75765aeb4604e8e029a527f0279fc56a94dc013b2d412841e1083e3911270cf84213fe7df0b8c20b2c101f3cc8109dc56998a65083f60621ff39040b307c6b99f0213d987bb4c2810997c530d74d085d469c0f8bc8426e9fe4278b421a9f16f7f7a610aed4adaf6f3086e6b7e58774043285369d387821bf56d6daf26107faed879633087476edc58cd04444e9feb156c21e532c03b984112a9ebee4a4c0887cb3adbd62044f499bde770c227da41f2d17e11408fc0f0b46087bba30c2e088459f1cfce929c2349a4f6ad46611929d74fc95208dd7054909550472bcb09439b4238a4de0df6fe11fafd8813c7f08ef63e635df884678e1bfc5d4c2437798e119aa121eae468c78c0920c449536a10488d27c06209424af0c0b8451c1242f5bf07a3e07576ebaa456583a7e2e8cd5fec1c75c7800cc780eaaafafc118d0768d8596ea3d03ab9002b878141db6d4f393f600eb75540930fb0774ce2e15ca903b1158df1f53c1df72229bea260ed5814fd5f470787a8f8740110399867a71a35c1e665d4b2182a0f06a70bcf534079d66c5bf08983c3e802d6b0901e929b2e9a49a0f1fc2c983f0907ac77bbbb43703cc454d36fb8c1ed06035665c80ec4b86446bbe07c7e86ae29ff83daa113440a941f56b5c6516a60f8849f89209907e618b3946ca83ea4746ce5fd41fd7bb34edee60fc832d09c21a07bff394418ff83fdee4345bcb82062a05d699ea100b54def9f27081f6a5e613a3040737f1b0ac1420a4a9466c69610325ed7f89b208315d267194a03ebd8a20dfdb420f736f79494c1067a7781aadb083af55969390841e01ddd1cadc20f20f1b0f7e0108f86411ff4a0840e6c3569470429e1a39bf96c17a31510043440c8c0a90f1efc064fe07e18e08031f69f8023a2419679d007213c0c92312bd6d20065254aa2f73f832cb3cf1bd5a819322acd8fbc00ccd7dae631f70655694c2e6408309fb80267a2819b15f6f214980cc2543ab483a0676b2bf63ae3033241bc74820819de63c48e7780cea5bb819eee067322fa0f6598345db4ac40d2c19e54d0b8d7180d31ec3efc6c9063413e3c40be83526161e255641ab7608daf9860d484dd1b2adf06bded50b2cad03569707d07e981b05fc7d32f2a0d786b746d48606bea88f374dc83687d3668cab419a9bfdea72620dd13b81f711106e10002e5edf8378140cae88841bcd93cba1ea80de0cb504d6c407021ece3f08e0378a9a98f0eac1c21aaceddabe0dee5463dfc1706a96cbdf4cfa0387240a8890441c2b4c8fc14800e2930c32dce50706b82e7d999038d1e0653afc81c190ed5ae9620e3a014af51ef0717f2237ba3b835a933deeb4ec1cb03cea52c640e476fd546e2d072569ac9bbb58397410b1fd0c41caa893458fb60e5cb80fc92c9073865ab09840039b7deb39a39c1b122680e040e0eab7c3f90c580754a343f052f83aae103e6cd2c1d80c64ec91da0ec6db0475e3b0765f386f66c0027bf042ee666413cbacd7b0ee809fc8c93545df048d1bbd5f0b682872e67649f941422566efee5a0a22eaccfd719050ec2f5ab1478289e216d9d21814566cf17ec460a2dc4601e628051cc4b44c331828d2a92966658149072dbd04040a3f09f7e3a60052ab34d534800258f4796fce6814f1c9c05b33c0a6964c950a4a053e93257d898829b91a299096815047f7eddafa0a73ec492e0b60543e32ab49ff829e8c03be9c801516333a6a2060a7fc10cf5eaf054731a43cc45826a449bfc3ec0154deeb0e9fcc0a9f5157f2c280551e4e9c206e82a87744d7b7d8154a7cc0587ba0aa7cc0b7e7d00554fda435b4d02ac047346ba341562a9e7985c60aba7acc437f9055d8dfcb2aa10277f880e2142815c178a723ede0ae9505ac9d030572ef39b8b2982bbd9d9e9f72c15d90cc4a924c0af637aadcdc5057a49e99fa5802bf91f893dbf815f8912e2f7d60b03ab06fe70705116f24ff16d02ca6a5f5294d416562789449440b2e837378bed059af6fbc3a7582ce55a36e6bc4168d831727d1c0b489237d9bc705adcd075dcd782d68e7841e46814b77a98e9cd00b8f08690f2d005d258db880c102e60d44e5fc7c175d24ecaad4e0ba2267e14cbf05dcaf581176482eb39ad53651c178942feef6020bb7bcef37c270559fce8d031a02f8407df5823017d839b8a63260be24b066696305f58e1e849c782fb56b64a97e417dbce1cdc9b80bfb889f9847d05f9aa16776a583030077099fb415cfe71a4c49a0c3bae8081e930614206ce8672830edf3c3454b01858ec38a5d040c3e5b0038812061c8d745bcf3830f6809819ed81890d337a05d60b14b0a86f818063ec931f67fd8319c6b040e25418f319758e6220c6820ecce6b2063f195b772d6031e4505929d2018feca0673a400c8dccf4005d705a7068f794d4019a0f45b153640cd60c9997838065fd60d1c3fc0331ad0753f78019c0d7a6562ec0cd4f01e7dbcc0664ca0d4f5cf0339418674173819de7541588d00cdb6b05596a6067242dc89a2103403259f0cef019ee6e67b51c00cedfba4cf4e20685e4d8770ba03457427014450158a5346a14380d3912ee9c8a006a81c2856711034fec79c08e881a64316eea58c0d48989d9eef806a479229abd9034c895fc825301a8123e87b0e40d5da5a6f86ea06a4c66aef6270351911bed40381ac6a3ff274c80d604ed174a8406a5ac33e044a035af95798ced81604db763919c0d9743bb358c206ccb7209263f036cc292ac4b101b4871da3ac340d97b4a6ddc1406d9e8a40b3f8036d2359d382881b3620c95155c0daeb17d5ca6606e3fe3c14157036b7b72771bb81b5e30148bda40dcc354a92df206dfe64b2b9d4036cc68e5b54601b9db4e71761c0b631df7705ec06f18014fbd29037cf151a62bb81c08c57570f1c0de4aab39b03e06f186cc231d3037e70bc3f73481bd23d53f7c240ddf816c9b9fc06ff00a82ce5e037e29cbcbdfd01bc7ab09910a80e061f27a1708070766e0c47b4037d399e21d5381752ba12283180e5969ecdb5ae071d5e7f7f5b0038ee8295f4da01cafc10a866c00e482513185b4071feb42e34db039798e72519981caa65a99f4640e4758fb08e1407342247b6ad8039a803a114b281c9f4349b88c00e72a1d33c84605da31849477803a76b080c43601d5153e3883880ec2bcf4565a80751991098d3403a973577a8bb81d83c038a3ea40eae2babcc15207587b61b311003b5aa9e48ed081db24227a78b00ee21f271558207846e4ae06d603c2c2f21bff7018c6a8536da200f703175fffdc07b524ee2c1dd03d8af821bbef01efffa02e9b0c0f7c54590fac807b6cd398bb5d03e3127b46e0a01f150931510e40f763eb8cb52e07cb04b43e05a03e57dc393de981efa9ded975d00cff0597e5b3e07ebb5d8c86fe03ecce418553101f9c934c2a5a00fca41ee0ce1607d4a067aaf5f03f0f086b705101f84ae98c9fc00fa52b4f878c807e4fa04311e703f3617bf750381f6482ede1b240fd8cdf9a2596066b2358154ab0403214bc8803020550b6f13bb41031444e3014e081671b3e5594040b6e1217e7f0204deb8727ba8102970a7e04c20815085a5c28604096b8bdd5e60205d68898e914102d3da83efa606c3394f08b54041d5d31f6c65820d4b4701ab84106a11a545eb208342c342399d0418cb61d0107820d994d58d4141066f349892dc0833c261a95a1041bd3074460f020e33e20665a41082c182a808806c17d5d6b7d60438015d3081f021c2c875e1b3c10e10cb4f9ede087608e1734d0043ad9d653493821f26e67c18c010fd673740b640883bbd362b55044499aff010e0223009ab210bc0df67faaa7ff408bd3c3166da70460284a21aa3822f3b4200b388118047a18c4a608c0742d309020461c9408fe4d0231c62e8b2b48119095008b80e08cc865cf81ad0467d5e34ef8601da19c0c0ecc01201c1328c04c0904b57ae54970480ca863456c0241d5fa54877c1209918ccf082090becee964440484f7f86f583024466243d6ef8121ca8e2f33340786d11a6f927049e2e3bf7fc2024f4bcac9790c126d2af9699420939a1cb03225049b1fe922e76024ea4f3282e701273f694ae74c093d9c5d376f1049e7377b3e0e825063f877fdd80f966bbad0bc20974e7447605704bb69d01fc6f025d1775eca1ec12f4b35dc443c097917320f50104bfb86123f7802605e950cce78130c16096a9be08164e94c4f5404db105d9463a026e3509841f04136c1140359bc09ba4e05b894a04dee27658606027044693fc188139382fad171e09ca0e3d2ed6e0424f27765d000283451c303d48141abe837508e0a15f9e805420050c256be626d02873e4df5b0ac144ac6d2efba00a28d6b5d2ad605173b658efc602291c286751ec14cc70c133fe80a65e59e724df0533421c224db02996b87ffdf6814d378f202f820a6e14e472ab105383af7fb9ac824054d88c2d48155313452e0e40aa60aae0e6b005537aaf0ea7382ab4f5985fb0c155e85cc2728c0ab0fb8261de7055a592de167e024e1ce2a68d2815d562e24e5c80ae5d93279f070573fdf304e2382ba0a11e4eed415d33ff3b96740aecc7153c291057ac2a39976d825eb26e521d541666b45c4a9fa0b31938bca357059baa6c66c6602cfcbf0afa538168c928c7197e0b4d841d6ecaa05a9d70b809740276a72400babc173691583d27a0b9d674c063c705d1094ab1fe382ea2be78e33a41761bbc7e9cf80bbb7d364a8fd053bda5b5faa102feb0810694dc17ff3ecca8dea0c05e57049d3b0605d6c969d418303eb58e7ff241829934ccff1e0acdd6215c5310629d100f3e6a831531a781704c18b0d6dc27fb80c5e16ff5e2c00632a9fa4833902bf6ce21e38f81959895eaad100caaa60631ed50655b18d93b21032bbe187fecec1965ae1dc6e740b69834881fb20679a7abfc2ef033d6575c5cf5c19f7edc52b0080d05d6e614eff06894cfb8ae3282f4b63371bb241acb40de41c060d6ad25989bf006b893ec24184035f357d5124801b14dec3064d60c4dd24fff63f06eeda16d25198379afb828edc01be58726baa5a0dff0d32040c7070636d491af4033a1b839cc1f01ca903ec7ae580e503cfd93eec072affd4a011e83986549e611f01ac3ce302a4b60ea6fe7fa4859075760ff2023383ae93a44a9d341d940c68128700dd2749084a6f0786dc8efa6a603c3aa7e7653601e3cd39980ec40df0cfffe8d3407bcb15a1b68c83e2cf098d22781f3c7f01caf120fb31ea4c9dfe074e94535b72e0405812bd1e3642037bfb9a2c8a1032bdffab273082466902b93483d1f4d4162aa0216337d15b70410c1300db3b260869be3d10d6a03fc3de443414822384e3376146112015e79dfae089b439e6552204172612de5c40232ced7ea622811a8d08216ff808deced13e4a0043bcab606787024342f6dbcd90123b07e93716c0930d0d7ccfeb84697bacd12db025d1f6bd761f413084b33213fa099412b5aa680049d4e7cc16d3c273016d1cfd0213bc8a2a63af709933e09b86080509423fb0e430287b715c285c013a0587c97ecd0a556b92e09bd05324f2e80edc429e8909b5bd3814874a13aabfe0abda26b3e73d056df6078923842ac4f97b88364165c5296a70a90b4e53634afbd8593236b3520242e90cb863801c16fa75ffd79f10bedf74ff554e860456a4c8e27c2fb0da25e3a6018a9ed35dc7a60c76b9a5328ab06342fabb69ebc335d7b5a5248419b3b2c49f4280d55aa53b2b6086a76875abb898374a1d1a7528a1c160951dc8000e1436a8b5b1b8740151008387c3a33a8a90c8fc1dee342a18a6f0f1285707885487c579836187b83f1a19422523820a7d7f6db21d1097a27b73656088f8890085e5045879e8cb176e2383c520a059d124de145f8c2a095684132bcc0c4d7e90a2a889027e8eca25cfcb14a3e88326f8d8ab06502159d4057fd7424f5fc42d84f3fc31a9617ae31cd910800c68349cc5244067b409738a7023646d5393223e1c8e6b34d5b090f23f550aaa00480da635abd7f244e01f4e2eae42539cdafeac39144ff4867999e8b3876f69136ec6579f634c8cfa3ad19da8248c4a3d194904416897fec576df475d8b5a8deffa593
theorem c45 : lev 0x1000031af0c2a2293 9 1678 (full 200 v44) (full 200 v44) v45=true:=by rw [← ShrincsGolfCandidate.Match.Cost.Folded.same]; decide +kernel
end A156.Tilt
end
section
set_option Elab.async false
namespace A156.Tilt
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
open Shp
def J : ℕ → Jn
 | 0=>⟨5,5514,0x135b9c7afa43afc622f61fdcf6ddf72ea,285920127474071,285920127474096,0xfffff7dfa884fac6,0x1000000000420991e,0x10f34ba1e525f4275,0x14305c72e3e717c00⟩
 | 1=>⟨5,5860,0x14949e56339f557fed1cfd8d7a8ebd7ab,307429885699443,307429885699468,0xfffff74327834db1,0x10000000004c58dbb,0x1124f6a34a006f0a7,0x1430d916aa5cddc4b⟩
 | 2=>⟨5,6502,0x12edcaa785a1dcdc42b5fe372a90fd1a8,278373357423464,278373357423489,0xfffff8169175ec8f,0x10000000003e98e9e,0x110d314d9c62db44b,0x1465d1064736532ce⟩
 | 4=>⟨5,4903,0x14949e56339f557fed1cfd8d7a8ebd7ab,307429885699443,307429885699468,0xfffff74327834db1,0x10000000004c58dbb,0x10756ad45fec04760,0x13621bd3aab58408f⟩
 | 5=>⟨5,4903,0x14949e56339f557fed1cfd8d7a8ebd7ab,307429885699443,307429885699468,0xfffff74327834db1,0x10000000004c58dbb,0x1080bc5781c52c7c5,0x136f703452a56585c⟩
 | _=>⟨5,4903,0x14949e56339f557fed1cfd8d7a8ebd7ab,307429885699443,307429885699468,0xfffff74327834db1,0x10000000004c58dbb,0x108a773254a1cd24c,0x137ae5aa258484b65⟩
end A156.Tilt
end


