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
  v.toNat%2^120 + v.toNat/2^128 % 2^64 % 152 * 2^120:=by
 rw [project,BitVec.toNat_ofNat]
 apply Nat.mod_eq_of_lt
 have:=Nat.mod_lt v.toNat (show 0 < 2^120 by decide)
 have:=Nat.mod_lt (v.toNat/2^128%2^64) (show 0 < 152 by decide)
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
    refine card_le_card_of_injOn (fun v=>(v.toNat / 2 ^ 120 % 2 ^ 8,v.toNat / 2 ^ 128 % 2 ^ 64 / 152,v.toNat / 2 ^ 192)) (fun v _ => ?_) fun v hv w hw e => ?_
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
theorem fee_s0_0 : fee 6 7695 915098 0x10000000000000038784e10000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 6 7695 915097 965648 4073 564 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_0)) _).trans ?_
 norm_num
theorem fee_s0_1 : fee 9 2083 7695 0x10000000000000004234c90000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 9 2083 7694 23075 3765 52 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_1)) _).trans ?_
 norm_num
theorem fee_s0_2 : fee 8 801 2083 0x100000000000000009ca410000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 8 801 2082 19579 3528 50 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_2)) _).trans ?_
 norm_num
theorem fee_s0_3 : fee 8 524 801 0x10000000000000000430900000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 8 524 800 12734 3229 45 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_3)) _).trans ?_
 norm_num
theorem fee_s0_4 : fee 6 223 524 0x100000000000000000c2410000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 6 223 523 27238 3264 55 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_4)) _).trans ?_
 norm_num
theorem fee_s0_5 : fee 4 86 223 0x1000000000000000001ce40000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 86 222 49426 3296 70 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_5)) _).trans ?_
 norm_num
theorem fee_s0_6 : fee 4 63 86 0x1000000000000000000f810000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 63 85 35316 2922 60 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_6)) _).trans ?_
 norm_num
theorem fee_s0_z63 : fee 0 8 63 0x400000000000000000001:=by
 unfold fee
 rw [no_bits 8 63 (by decide)]
 norm_num
theorem fee_s1_0 : fee 6 7894 962545 0x40000000000003b6dae40000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 6 7894 962544 1007877 4073 586 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_0)) _).trans ?_
 norm_num
theorem fee_s1_1 : fee 9 2115 7894 0x400000000000004441890000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 9 2115 7893 23853 3752 53 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_1)) _).trans ?_
 norm_num
theorem fee_s1_2 : fee 8 812 2115 0x400000000000000a0f900000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 8 812 2114 20296 3505 50 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_2)) _).trans ?_
 norm_num
theorem fee_s1_3 : fee 7 379 812 0x400000000000000231190000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 7 379 811 21157 3281 51 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_3)) _).trans ?_
 norm_num
theorem fee_s1_4 : fee 6 199 379 0x40000000000000009ab10000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 6 199 378 24693 3117 53 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_4)) _).trans ?_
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
theorem fee_s2_0 : fee 5 6953 1494009 0x2000000000002e1ac910000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 5 6953 1494008 1966933 4081 1080 51 (checker _ _ _ _ _ _ _ MatchCheck.s2_0)) _).trans ?_
 norm_num
theorem fee_s2_1 : fee 9 1996 6953 0x20000000000003cca900000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 9 1996 6952 22790 3718 52 51 (checker _ _ _ _ _ _ _ MatchCheck.s2_1)) _).trans ?_
 norm_num
theorem fee_s2_2 : fee 8 795 1996 0x200000000000009a4d90000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 8 795 1995 20164 3471 50 51 (checker _ _ _ _ _ _ _ MatchCheck.s2_2)) _).trans ?_
 norm_num
theorem fee_s2_3 : fee 7 379 795 0x20000000000000231190000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 7 379 794 21510 3252 51 51 (checker _ _ _ _ _ _ _ MatchCheck.s2_3)) _).trans ?_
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
theorem fee_s4_0 : fee 6 6504 653172 0x80000000000000002857a400000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 6 6504 653171 811710 4069 484 33 (checker _ _ _ _ _ _ _ MatchCheck.s4_0)) _).trans ?_
 norm_num
theorem fee_s4_1 : fee 9 1919 6504 0x100000000000000003831010000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 9 1919 6503 21019 3749 51 36 (checker _ _ _ _ _ _ _ MatchCheck.s4_1)) _).trans ?_
 norm_num
theorem fee_s4_2 : fee 9 1085 1919 0x1000000000000000011f6890000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 9 1085 1918 11808 3490 44 36 (checker _ _ _ _ _ _ _ MatchCheck.s4_2)) _).trans ?_
 norm_num
theorem fee_s4_3 : fee 4 157 1085 0x100000000000000000060490000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 157 1084 92137 3702 95 36 (checker _ _ _ _ _ _ _ MatchCheck.s4_3)) _).trans ?_
 norm_num
theorem fee_s4_4 : fee 4 75 157 0x100000000000000000015f90000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 75 156 42548 3174 65 36 (checker _ _ _ _ _ _ _ MatchCheck.s4_4)) _).trans ?_
 norm_num
theorem fee_s4_z75 : fee 0 33 75 0x4410000000000000000001:=by
 unfold fee
 rw [no_bits 33 75 (by decide)]
 norm_num
theorem fee_s4_z1085 : fee 0 33 1085 0x4410000000000000000001:=by
 unfold fee
 rw [no_bits 33 1085 (by decide)]
 norm_num
theorem fee_s4_z157 : fee 0 33 157 0x4410000000000000000001:=by
 unfold fee
 rw [no_bits 33 157 (by decide)]
 norm_num
def s0 : Shp := .tip 8
theorem s0_ok : Priced s0 0:=leaf 8
def s1 : Shp := .join 0 63 s0 s0
theorem s1_ok : Priced s1 0x400000000000000000001 :=
 join s0_ok s0_ok fee_s0_z63 rfl rfl (by decide) (by decide) (by decide)
def s2 : Shp := .join 4 86 s1 s1
theorem s2_ok : Priced s2 0x10000000000000000010010000000000000000002 :=
 join s1_ok s1_ok fee_s0_6 rfl rfl (by decide) (by decide) (by decide)
def s3 : Shp := .join 4 223 s2 s2
theorem s3_ok : Priced s3 0x3000000000000000003ce60000000000000000004 :=
 join s2_ok s2_ok fee_s0_5 rfl rfl (by decide) (by decide) (by decide)
def s4 : Shp := .join 6 524 s3 s3
theorem s4_ok : Priced s4 0x7000000000000000013c0d0000000000000000008 :=
 join s3_ok s3_ok fee_s0_4 rfl rfl (by decide) (by decide) (by decide)
def s5 : Shp := .join 8 801 s4 s4
theorem s5_ok : Priced s5 0xf00000000000000006a8aa0000000000000000010 :=
 join s4_ok s4_ok fee_s0_3 rfl rfl (by decide) (by decide) (by decide)
def s6 : Shp := .join 8 2083 s5 s5
theorem s6_ok : Priced s6 0x1f000000000000000171b950000000000000000020 :=
 join s5_ok s5_ok fee_s0_2 rfl rfl (by decide) (by decide) (by decide)
def s7 : Shp := .join 9 7695 s6 s6
theorem s7_ok : Priced s7 0x3f000000000000000706bf30000000000000000040 :=
 join s6_ok s6_ok fee_s0_1 rfl rfl (by decide) (by decide) (by decide)
def s8 : Shp := .join 6 915098 s7 s7
theorem s8_ok : Priced s8 0x7f000000000000004685cc70000000000000000080 :=
 join s7_ok s7_ok fee_s0_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_0 : shape (Frozen.htShape 0)=s8:=by rfl
theorem price_0 : Priced (shape (Frozen.htShape 0)) 0x7f000000000000004685cc70000000000000000080:=by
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
def s13 : Shp := .join 6 379 s12 s12
theorem s13_ok : Priced s13 0x3c000000000000001a2010000000000000000010 :=
 join s12_ok s12_ok fee_s1_4 rfl rfl (by decide) (by decide) (by decide)
def s14 : Shp := .join 7 812 s13 s13
theorem s14_ok : Priced s14 0x7c000000000000005751b0000000000000000020 :=
 join s13_ok s13_ok fee_s1_3 rfl rfl (by decide) (by decide) (by decide)
def s15 : Shp := .join 8 2115 s14 s14
theorem s15_ok : Priced s15 0xfc000000000000014f9c60000000000000000040 :=
 join s14_ok s14_ok fee_s1_2 rfl rfl (by decide) (by decide) (by decide)
def s16 : Shp := .join 9 7894 s15 s15
theorem s16_ok : Priced s16 0x1fc00000000000006e35150000000000000000080 :=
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
def s20 : Shp := .join 6 379 s19 s19
theorem s20_ok : Priced s20 0x1c00000000000000133390000000000000000008 :=
 join s19_ok s19_ok fee_s1_4 rfl rfl (by decide) (by decide) (by decide)
def s21 : Shp := .join 7 812 s13 s20
theorem s21_ok : Priced s21 0x5c00000000000000506530000000000000000018 :=
 join s13_ok s20_ok fee_s1_3 rfl rfl (by decide) (by decide) (by decide)
def s22 : Shp := .join 8 2115 s14 s21
theorem s22_ok : Priced s22 0xdc0000000000000148afe0000000000000000038 :=
 join s14_ok s21_ok fee_s1_2 rfl rfl (by decide) (by decide) (by decide)
def s23 : Shp := .join 9 7894 s15 s22
theorem s23_ok : Priced s23 0x1dc00000000000006dc64d0000000000000000078 :=
 join s15_ok s22_ok fee_s1_1 rfl rfl (by decide) (by decide) (by decide)
def s24 : Shp := .join 6 962545 s16 s23
theorem s24_ok : Priced s24 0x3dc000000000000492d64600000000000000000f8 :=
 join s16_ok s23_ok fee_s1_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_1 : shape (Frozen.htShape 1)=s24:=by rfl
theorem price_1 : Priced (shape (Frozen.htShape 1)) 0x3dc000000000000492d64600000000000000000f8:=by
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
def s29 : Shp := .join 7 795 s28 s28
theorem s29_ok : Priced s29 0x1e00000000000004f5f50000000000000000010 :=
 join s28_ok s28_ok fee_s2_3 rfl rfl (by decide) (by decide) (by decide)
def s30 : Shp := .join 8 1996 s29 s29
theorem s30_ok : Priced s30 0x3e0000000000001390c30000000000000000020 :=
 join s29_ok s29_ok fee_s2_2 rfl rfl (by decide) (by decide) (by decide)
def s31 : Shp := .join 9 6953 s30 s30
theorem s31_ok : Priced s31 0x7e00000000000063ec160000000000000000040 :=
 join s30_ok s30_ok fee_s2_1 rfl rfl (by decide) (by decide) (by decide)
def s32 : Shp := .join 5 1494009 s31 s31
theorem s32_ok : Priced s32 0xfe000000000003a984bd0000000000000000080 :=
 join s31_ok s31_ok fee_s2_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_2 : shape (Frozen.htShape 2)=s32:=by rfl
theorem price_2 : Priced (shape (Frozen.htShape 2)) 0xfe000000000003a984bd0000000000000000080:=by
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
def s52 : Shp := .tip 33
theorem s52_ok : Priced s52 0:=leaf 33
def s53 : Shp := .join 0 1085 s52 s52
theorem s53_ok : Priced s53 0x4410000000000000000001 :=
 join s52_ok s52_ok fee_s4_z1085 rfl rfl (by decide) (by decide) (by decide)
def s54 : Shp := .join 9 1919 s53 s53
theorem s54_ok : Priced s54 0x1000000000000000011ff0b0000000000000000002 :=
 join s53_ok s53_ok fee_s4_2 rfl rfl (by decide) (by decide) (by decide)
def s55 : Shp := .join 9 6504 s54 s54
theorem s55_ok : Priced s55 0x300000000000000005c2f170000000000000000004 :=
 join s54_ok s54_ok fee_s4_1 rfl rfl (by decide) (by decide) (by decide)
def s56 : Shp := .join 6 653172 s55 s55
theorem s56_ok : Priced s56 0xe00000000000000033dd86e0000000000000000008 :=
 join s55_ok s55_ok fee_s4_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_4 : shape (Frozen.ownerShape 4)=s56:=by rfl
theorem price_4 : Priced (shape (Frozen.ownerShape 4)) 0xe00000000000000033dd86e0000000000000000008:=by
 rw [exact_4]
 exact s56_ok
theorem ideal_4 : fail (Frozen.ownerShape 4) ≤ 1/2^32 :=
 bound price_4 (by norm_num)
def s57 : Shp := .join 0 157 s52 s52
theorem s57_ok : Priced s57 0x4410000000000000000001 :=
 join s52_ok s52_ok fee_s4_z157 rfl rfl (by decide) (by decide) (by decide)
def s58 : Shp := .join 4 1085 s57 s57
theorem s58_ok : Priced s58 0x100000000000000000068cb0000000000000000002 :=
 join s57_ok s57_ok fee_s4_3 rfl rfl (by decide) (by decide) (by decide)
def s59 : Shp := .join 9 1919 s58 s58
theorem s59_ok : Priced s59 0x3000000000000000012c81f0000000000000000004 :=
 join s58_ok s58_ok fee_s4_2 rfl rfl (by decide) (by decide) (by decide)
def s60 : Shp := .join 9 6504 s59 s59
theorem s60_ok : Priced s60 0x700000000000000005dc13f0000000000000000008 :=
 join s59_ok s59_ok fee_s4_1 rfl rfl (by decide) (by decide) (by decide)
def s61 : Shp := .join 6 653172 s60 s60
theorem s61_ok : Priced s61 0x16000000000000000340fcbe0000000000000000010 :=
 join s60_ok s60_ok fee_s4_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_5 : shape (Frozen.ownerShape 5)=s61:=by rfl
theorem price_5 : Priced (shape (Frozen.ownerShape 5)) 0x16000000000000000340fcbe0000000000000000010:=by
 rw [exact_5]
 exact s61_ok
theorem ideal_5 : fail (Frozen.ownerShape 5) ≤ 1/2^31 :=
 bound price_5 (by norm_num)
def s62 : Shp := .join 0 75 s52 s52
theorem s62_ok : Priced s62 0x4410000000000000000001 :=
 join s52_ok s52_ok fee_s4_z75 rfl rfl (by decide) (by decide) (by decide)
def s63 : Shp := .join 4 157 s62 s62
theorem s63_ok : Priced s63 0x10000000000000000001e7b0000000000000000002 :=
 join s62_ok s62_ok fee_s4_4 rfl rfl (by decide) (by decide) (by decide)
def s64 : Shp := .join 4 1085 s63 s63
theorem s64_ok : Priced s64 0x30000000000000000009d3f0000000000000000004 :=
 join s63_ok s63_ok fee_s4_3 rfl rfl (by decide) (by decide) (by decide)
def s65 : Shp := .join 9 1919 s64 s64
theorem s65_ok : Priced s65 0x700000000000000001331070000000000000000008 :=
 join s64_ok s64_ok fee_s4_2 rfl rfl (by decide) (by decide) (by decide)
def s66 : Shp := .join 9 6504 s65 s65
theorem s66_ok : Priced s66 0xf00000000000000005e930f0000000000000000010 :=
 join s65_ok s65_ok fee_s4_1 rfl rfl (by decide) (by decide) (by decide)
def s67 : Shp := .join 6 653172 s66 s66
theorem s67_ok : Priced s67 0x26000000000000000342a05e0000000000000000020 :=
 join s66_ok s66_ok fee_s4_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_6 : shape (Frozen.ownerShape 6)=s67:=by rfl
theorem price_6 : Priced (shape (Frozen.ownerShape 6)) 0x26000000000000000342a05e0000000000000000020:=by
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
theorem excess_0 : excess (shape (Frozen.htShape 0))=0x11a1731c00000000000000000c992edf56ddb700:=by
 rw [exact_0]
 decide +kernel
theorem joint_0 (A : Scan (project 120) residue) :
  pr (fun o : Shp.Orc Node Answer (shape (Frozen.htShape 0)) => ¬ Ready A (shape (Frozen.htShape 0)) o) ≤ 1/2^33 :=
 ready_dyadic A price_0 excess_0 (by norm_num)
theorem excess_1 : excess (shape (Frozen.htShape 1))=0x124b591800000000000000000df1e5f7aeee4200:=by
 rw [exact_1]
 decide +kernel
theorem joint_1 (A : Scan (project 120) residue) :
  pr (fun o : Shp.Orc Node Answer (shape (Frozen.htShape 1)) => ¬ Ready A (shape (Frozen.htShape 1)) o) ≤ 1/2^38 :=
 ready_dyadic A price_1 excess_1 (by norm_num)
theorem excess_2 : excess (shape (Frozen.htShape 2))=0xea612f40000000000000000086c24b68cdb0d00:=by
 rw [exact_2]
 decide +kernel
theorem joint_2 (A : Scan (project 120) residue) :
  pr (fun o : Shp.Orc Node Answer (shape (Frozen.htShape 2)) => ¬ Ready A (shape (Frozen.htShape 2)) o) ≤ 1/2^44 :=
 ready_dyadic A price_2 excess_2 (by norm_num)
theorem excess_4 : excess (shape (Frozen.ownerShape 4))=0xcf761b80000000000000000067936e38aed4e00:=by
 rw [exact_4]
 decide +kernel
theorem joint_4 (A : Scan (project 120) residue) :
  pr (fun o : Shp.Orc Node Answer (shape (Frozen.ownerShape 4)) => ¬ Ready A (shape (Frozen.ownerShape 4)) o) ≤ 1/2^32 :=
 ready_dyadic A price_4 excess_4 (by norm_num)
theorem excess_5 : excess (shape (Frozen.ownerShape 5))=0xd03f2f8000000000000000006793805d257de00:=by
 rw [exact_5]
 decide +kernel
theorem joint_5 (A : Scan (project 120) residue) :
  pr (fun o : Shp.Orc Node Answer (shape (Frozen.ownerShape 5)) => ¬ Ready A (shape (Frozen.ownerShape 5)) o) ≤ 1/2^31 :=
 ready_dyadic A price_5 excess_5 (by norm_num)
theorem excess_6 : excess (shape (Frozen.ownerShape 6))=0xd0a817800000000000000000679382520a2fe00:=by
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
def v43:List ℕ:=dS4 0x10000635e22052b96 46 70368744177663 633 0xc6c5fbf0d99c0000000000000000000000000000000000000000000000000000000000000000000031b175574447000000000000000000000000000000000000000000000000000000000000000000000c6c5aec9500c0000000000000000000000000000000000000000000000000000000000000000000031b1620d65a10000000000000000000000000000000000000000000000000000000000000000000000000000000031b15868791c0000000000000000000000000000000000000000000000000000000000000000000000000000000031b14ec38e78000000000000000000000000000000000000000000000000000000000000000000000c6c5147a96cc0000000000000000000000000000000000000000000000000000000000000000000031b13b79becc0000000000000000000000000000000000000000000000000000000000000000000000000000000031b131d4d9c40000000000000000000000000000000000000000000000000000000000000000000000000000000031b1282ff69d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c47a2c5550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b114e635ea00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c42d05617c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b1019c7cb400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c3dfde8b9c00000000000000000000000000000000000000000000000000000000000000000000000000000000c6c3b94b2be800000000000000000000000000000000000000000000000000000000000000000000000000000000c6c392b7d3b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c36c2482f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c3459139b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c31efdf7f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b0be1aaf6b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c2d1d78ae000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b0aad117e60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c284b13bc40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c25e1e1f700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c2378b0a9c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c210f7fd3c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b07a993dd9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c1c3d1f8fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c19d3f021c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c176ac12b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b054064ab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c129864a540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c102f371600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c0dc609fec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b02d73757b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c08f3b137000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c068a8587000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c04215a4ec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b006e0be39000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bff4f05454000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bfce5db748000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bfa7cb21b400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031afe04e24e70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bf5aa60d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bf34138de80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bf0d811640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031afb9bba98700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bec05c3d7400000000000000000000000000000000000000000000000000000000000000000000000000000000c6be99c9dc4c00000000000000000000000000000000000000000000000000000000000000000000000000000000c6be733782980000000000000000000000000000000000000000000000000000000000000000000031af93294c1a000000000000000000000000000000000000000000000000000000000000000000000c6be2612e5ac000000000000000000000000000000000000000000000000000000000c6bdff80a274000000000000000000000000000000000000000000000000000000000c6bdd8ee66b000000000000000000000000000000000000000000000031af6c970c9d0000000000000000000000000000000000000000000000c6bd8bca05a80000000000000000000000000000000000c6bd6537e0640000000000000000000000000000000000c6bd3ea5c294000000000000000000000031af4604eb1000000000000000000000000c6bcf1819d7000000000000c6bccaef961800000000000c6bca45d963f1af1f72e777
theorem c43 : lev 0x1000031af0c2a2293 0 33 t0 t0 v43=true:=by rw [← ShrincsGolfCandidate.Match.Cost.Folded.same]; decide +kernel
def v44:List ℕ:=dS4 0x1000edace12d2e8ab 51 2251799813685247 757 0xea86cbe3e9161d5bc2dee396a3c504d6c2ae2c7b3e3bbe68b30f82aaa3a8c191ef5614b984a83cebb474a91947a755bf2ebc10f3a15a7bef2e1e59328c9cc283c9b863aa8ce07af0f54023808f3c5e5fc846d1e7d62bb54fcc378c5f35d54d46ff225498b5e8e3d5fdbacfc71c66d85e6b256387df090516d4704905b91bd68df4fc6b191c31bcf3b5c338763779566505b386f8620e136118de2e8a2a69911be8d2fe5593237911c0e868146f02538b3dc68e05beda5bc0a1cd633321d02a3a9275605ae10758626e606958ea48771b4b481cc3a2965ed3a3a00827a56ed4735db792090b0e6191c229c4f1cae40a7fea5e3a4c5c21f8b3865451f8ea4320c987646b82eb192148014c94a3190f81277dac6650ee59077b8d1a8e1a56a501a8fa0751b95a354d5ff2e0df06a5075a92a1f0d386ca11ea201a4c3772eac2c345a49033649466d6bdc350020d09f36a4f3d21a192ce26a95634eb4d3807bd468f5d97fabd38d130ac44e0a41aa6b6b25fd68367355050df686dfe11970f310d8d0d3bbd51e1b76a8d54d3b0369ccfb7ef2bc6c990e2174938d8306662d0861aeeb0fa62dc435bed5cbfcc505d3fe85597bc0ba9ea929880516c5d1512de0e2e6e7b25d6f6c5e95fa784dce8c0d6fd3cc3ed185c4c4a91a7a30d129a555470616050db14860c1e8144e85b8181b77232d04a2ffb9080463d45dfa8f1e3eac8bf50ca16712917db78abcde523010750003bc860c13afbe06f0c018693dae3817e9dc2bacb0c2fbb75130c8805f87045385f48bf36914d444618f5d7845b88e328a8f45a5560656bff436e820ca6b78acbfa51930899881328321ecd6eada3863c9fbe89e1a0c6e11516407d185cf73d8996c31a7d06981104648a632c81e40c8d90c6efb6314eb616952a002a99fe58d5564568368bc5a440ae8a52b903d515e16ead8f79c2a9b0ee2306d857402feb753c0adbeca67e5ea159b6593980e62b0607d6122e455d6149e22330ab383b950467155c06b66d9762af813c365b7c56d7c756666a0a89b4f86184a1597f0ab510f22be82528e4404596d937a4adc0b4b151fd8b1216a84acca47522d45b2affb3505a21712a9cca0b38c64a0936d15bf94c8f7b742cafe10345f10590c92db86d10b1a77b2ef074162c0aded7aaa2cc3338547e4859ecb151f1160b2a5979349d3166c38dcfe9322c92b8bcff03c5d71a71d268c0bc32d01692b4178902471139c2eeda7eb83a285d5db0fb56040b9f13e00e026128435ef5dfb624ed705446eb4474501b5c831893c733c43aa11272c97f35aa624f812e1ec8604b06eef7436b0951df54b79d7128d2f217bd502544e7b921d004be578e8f58b09a0f462f7601136f56be37d1a25b27cfb626384e5ffb7215e389c3f2f20965513735cf2d53b026bd1f05693704d2ce396030f899d842b10635132e47d92659a2649c30d380904c79f7ccbb8d093e46a92aa5413809abde745a26e0f8a0ef65c4d527a11d4e489ae30059e02713b63edb54b9a280eab42f1cb450e7fa7d2e8a0a27798e8e6b213a3e43d0757a28afc720f5cc851008a3b7a8d8a1447c1f55ba1413badae7d1a280565ed7fa844fd6a43f39f809f62a8a5c83113e70367a63ca26720f74f0bd8517c5cab2ecc8a1b81c3267fa1421a94c8a76c28c5739b3f2a8530c840443fb8a83dcd062fdb15286c1a6d1c22a580520158c83c5e2786709c07f31573099e80fd51e32ca6a41f8baa1e0735c3eea879caaf187d5e46a78a9e0fa6ee127b4261f386158765a03e6254f9eb5887c9f62dda7790f91249e9ae5e1dd795d8451603fc25a7e2708880118bccbbe410310dcc539e420c3b759e2ec841edaba76852084761b67ecb7108d955a28014211523b3fd75441ed6be14c2a08382dc016b9f0f9480f6a826e20dc193c43c9c416bf5f6d0c3082915155a8e71043bd14fe78c2081ba220ad6040dc7eb7c378881ba31e35bc7104b19f5efe9821052ac3377243eac4d17823b8870ca57ddd03111180726f438225b4a67b3aec4504963ed9a2889f88a91a2b411386835513d02254d565aded04461935fcced08862ac52a596101d0cdc6f3ce221d3ec7e8b1c4403e84edc08087991cc5b17810eea0ddcba5e21cf5ac40971843884027db8488974e52036201130f7482f3ea20bdd78711e0c471eb675869388f5730b4b83a11fbe14d05f94240547ecac6e447e37a4c787808f40d208437c11d80d5dc7ee2238f98d67931042c3d9c8752888e79c0ae734211c1fbbc843fc23693f096c63c46a9f3fc58db88d1a380172ff11b22799edb3417f744f61ea782fd0e0e56d0e8603d243977520b011aba5b28c18c1c9c77203031d389131e6286418d0cece300c89ef96527141916e9e0f05e83222fe356611064180f2cbdaf0c7b507eb91ec18e558fa6ab9831a9c7c0b76a0631b9c0619e30c5b8906f8a661689fe22ef2d431ae98790c7f86316beeabe640c5b90099a02e18ab55d3627c031440573487c8626bd7c732640c4af9f72a74a1893411b3742031f43770e2eb8640e51a44de50c8b881fc8b7e16fb061a0bbfc33bb6d1dff4406825cb18b6110d1410d422f2e1a3921d266d44347bb9f003c1868e3709530c50d167f57878721a1cf21b70e843415da90b4be067e2702acb620cf39400272c417af43007939034112e52facc067d2079760ff0cf1fd41d0eea19d6b737b06dc3398d3e628d9067131584fa370cdfc0016bf8419bc5b78ee144343cb04448c106ad8e4b7186c0c41e8df3e4ba1b655d2c7899c36f9042161e806e1a2466897a0dc246e7ba9be1b7928112c6dc36cecfc3101586d48a5dd1d750d9ddfcf30af21b25dd66ddc743127c01c0be906d42bfb9d2bd0d9badf8c76041b2159c2b8804361f2a484aa806c06ca9b31120d7b9ca7c01541aefbd9a94ca035d5c3ad093406c6126de3a670c8578b09888e1c7c54fde2a7c394b951d84d507300590932300e65d72f11aa01cc9871ff43ec39793d04359b072a253bfc61f0e492bdfbfe2e1c7e2f841b78033a5be5e840b8729f3ca342970e43b6552a3ea1c6c6e2f4ee7038b2b68dafcb071310ae61e490e1f7d86e36a41c3553affde40385d6c9e0030064ffc9fe3c7c0eb203e81081a1dbe3a22fdbb03bd9ddbf61ab07837cfa9487e0f12f63ffffcc1e2661492c83c3c3249df9cdd8780d482667290d977b934a7e40f23acf4c15341e30b65c3b4c83c36e1059c600781da9ee74d80efa6bd5c5b501de62d839e9883bbd83bd6b3907741984b21380ee1be7195d5c1db7e8c7ae3603b5ad7496ccf0769081b7ed440ecfd582674e81da058b2eb8f83b348bb659d50765484ef41040bca9ee4fef101e02312a923883be996060589077cf802c51a60f09b97337a001e9f539ad65383df0c7f41c7507c5d240b66280f9a494dae2701f58f645d50403ee3fb2b190407e0c4c610cdc0fc76c1f7df941f952f5a5a4783f2d3b90ac7607e86856676520ce736dd446602007996dd46083fe18ee35fb707f65db0908e20fe4ccd6216941fb98d50274b03f46ebd8c9eb07e383cf26a940fbcd923d65941f6ac653693b03ec75f2c28d307d4d7aabb5aa0fa21c20257d81f365a53e87d03e5c26e40d0c07cb8acf7e1120f922971a7a3c18db47c6985603f29cb6d896507e25a1ec78de0fc0a611838601f75149ce6d783f14f1418fe607f0ea8fe1b281006bd9761f342066f9074322041f9f2ae5558084e7b7b2828e10a4620182bf42157234c9a0d042abd0ab844f0853ff8cafa420de8f3c44f26421bf176822b1043476d7aee810861d6673868a10b55297e2e48215fc2024e170428bde3192d8084adc05d74aa1088eade62908210b21f54517041eea9dc72440838a0b318e7610678ead121bc20d1048e9f04034da4f0c9bb908502060dfb781094094b7c7782121299bf60e84217842d03c6083e1bc8cdf7e107892e5329ac20efada2b6508420bbb52828f085147e43028410ccf29dace3022020c543401845446155d12708b744daa43c20eac0e9e24f6823752348a2d4846c731442b1108d915d94d37c11a720df491ec2333945c70950464a4c8cc01508c48037f90b6117a2b337691822dea36828a2045a54d09dbcc08adc4fc73b72114ffa55b49401c8f2342168e846296eaab24b08bc01e55b1221173e94c4967c22c9f5ddae0b8455d55edb9b308abf69f2c50a114d92543f264228772d3f22884520eff0eaaa08a070663177a11415d14d3c5822d3e52e10420372df9bbbd8309097e22fdc3c1271149b1f820252e7c7849b004a6472aea699094e560140a7012946b52f423c2524faa5dcaf04a2e8e127a1f093e8693c2818127ac7e27cfbc24d83dd1ecdd03d628585be5f0952fe10040d2128d1d6ec387c24fec90eda5f049bfc8a7cacd092e6a0c6e88e1259a3ee2d0b4249210aab0c48490884be681f091e0c198bbf81230133a18bd02468ac4c743003a66e787c76f0943761546d0a128fbb9dab9ac2560206dc46c04b7259371871097c087d24e90132ab9a41ed6c26fde133bb9f04e66e9c55e4809cbab647629e138ce1c6a5ba42041902c071684f4fe91387e809e354fb17ec213aa17921af4c2735ad2ce68804e13c74ee6cf09ba86c60d43c13660269bdff826acb5eac39a84d36f6adf882099f721df83720ff229efbb8902710fe504b9104dfd73b174fe09b48cc37959e136701ea3742426a9710b9ea204dade367fa4109c76322f712413c86728a170427d32f7abd5d84356af96ac590a712cfe715dc14f551fbbd1cc29bfd42978f185367f4248d690a617eda4918a14b90f02117602945fcf493968525a7eb734860a42215fc0e101476b63cd0ddc228da1299998052d6481099610a521f77fb16e148b02ecfe8102908b6bd19b1051bf93b60b5d0a361ac938382146084284146028c47d60a3e18438ea45cfee20a965b30bcf00155a6bce914ec2ae7e2e85b708564799aba37d0aefe37ed2f3c160ec840babc02c0c18fbd9a3057b9467ed6240959da2e6dedc162e7e02d7bf02c12ae65a99d057da837ea5c00aec4f4684e5c15c199d83262c2b694781d7998567f9b4362c70aca75d03729811fa0a0bc230c2be2bd3cac870577d0c898ed30ae9ede19897a15edab2e317f02c527b99db720597e8c3260ec0b4472f97235413a8a307978602ef35e6c168f85e4a230f17460bbb85fa4bd0017644eb6b0ab42e902f4e711b85cb2c04973420b8d25d5c3e7e13ecf262d33a82eb3a75d903705ce22512d1a70b9305e6bd20417105361cda482dfb71eeb32c05bbc10adb7140b7aeb05b140a13648da3225502fdbfea85553060591c7e30b50c1db0bf5e67e18581c87bd33830f2655131c60634fe48188b80c6556837398c15abf67dbfa0832015c5dbabe0635bf0c201af0c596d17445361893f503ad82030f48f5404d4861a08dbe21180ac649bcfaeec18b20a8e49d343133cdfac34006292adedb55f0c73dce7a0ff4192c6962965e032cf22c7033f05bce8e46d17e0d0c77f258be21a77930e91c34350cf04e34e60698c1ebd7cc30d20fc9f965dc172bc25c7ffac34f2c63e24bc06944222179060d1843f7f43741a171cc8c2a243408123a0b8d05ba263234a120d56fae11b11c1af1202465440365c1c994ff006d7b5bf947a60dc08091b5b2e18fd2c4b80220389039d14a510719db683df5e0e1a18c242c321c07e214de5c837c56f20987006505ccfc53dd0e087df4c1c4a1befa4f43dc6037b1ca16b17306fa39e7602da0e2217e3b8cd019b609faad7083abd5981b3f8876021eee1d9e0eca4290ed85e1dd22753e357c3821d1dfb6410790dc4cac66c0f061187079721de0d50a79be43b869e10609c86e850b1a57c30ef6f77d360001e1d7c06997603d12418829e786f445ecf30020fd473ded25ce1fc310fae45643f8e6094ef8987f7958ea37980f01c5e9a371e2072398812b54405c488818448801a033679310fef4851a33521dc11680c1404412cf5f1454d883fe3c2e9e9610af7b2d8a4541f3586756d2d844692c16479b088ab566ceb1e11545219929a020c1c5bdf519c45549c058c80889c4c2e587941129f9c65da1420f94e8abfac84716cc9fd86a88fd11034133d121abee0c422a221f5e35fb74c49b273f148b80940fe413ed8112a15e7d6a2fe237bdf563fbd44a572ee19c938954393cbdee0124e12dc6e73e26bb1b22db3504e1eb10853d1095b02842c04d13dc17d3f6a8a27fcfbc7ff4bc5066fe16855c09b7e61351b74143c1d80757b6292b3ac4dc868514feb0cd1588a974a1363da21543fafe4f9c22938719785ef45651393c6cdf0aa694de9fb3715e632969f3fe2c9297922817058ef66bbb8638b7d3b60c049b17188c1d0971c2d848dad8816c5de5fae050db0bb137babddb9184d25c3dfab63098637dbb73464422adfb2cc0c96dd6b1dda418ed30dc64802331fa5614435c67fc0c647c248d75827dc312a1b0e99e26f56e371d2eec752d46ddebb45d9fa0e1c4ac07f9d91d19b760494cc3bc79a0849a40780a063493170f1a0221746971ef2639a60b08407d1fb4cfd5c849a95139e3d90a9c93e3f53721f4a37bf5c7c47367fadecb5892f767482f75129635da4c69d262bd85642afc506244f794420a5f0c2f880cf156957f9e4eb92cef0799890925ddab892578b0c5452567259d99f1a375fc43337bf99ecdfa6076359b46aa76103310dfef2e2a3697c1e0dd9a502abcf797ce8bba8f3d04a4d5d8f483d9d75f66bc9f4e572c0
theorem c44 : lev 0x1000031af0c2a2293 9 1085 (full 200 v43) (full 200 v43) v44=true:=by rw [← ShrincsGolfCandidate.Match.Cost.Folded.same]; decide +kernel
def v45:List ℕ:=dS4 0x1007dbece7fd1447d 54 0x3fffffffffffff 1009 0x2d060fc13c8210abe895842a03c2d50c6f1cdba00a7a0524715ddc2c14e99df5b910a8c838860c4902c31f0f60572e0acf487480a1d82c995fe26effb0ae7547a4d4c942b013d482407b0ab3edddcc69982b395bde8a3620ac7bce6cc898c2b6150e941b120ad57813c5144c2a2836ab1a4ba0a85a70e3a10dc2a5504af004720a93d9c86bc36c2a5e8954472040aa719e4f001a42a575a1a915950a5506455f983028f3015df21880a60fc427dd12c2936aaee026590a691e98bae2f42975046253b470a736999c1f9f0283dcb15658400a1d8b24cb5a10285fef7640f890a28eba12b6e8828ad831493c490a3860a6f420f0290d7e86490880a54158212a9ec27f9fd9ad65140a0deb379f34d42857007e9738a0a21e2952ee59c289e67d001e720a35c2636f9ff828bb4d2feebb90a3cd25113ca902751c45112c0909e3dea26a2864277d7393d96fc09eae5f6d0d1f4279703f5a5d1309f58f29a1747c27cda862d7f0209ff5ee73ce1c026753afb1729b09cf57d2e1092026f0793a46d1709d1f3fe3f754426b45403dbad509dd5798605958269f8c09dd85b09f32381a6042824c5fe6e94c6a099a48bb7281f425350ddbc96c809a5f596eb235025d6d25e16d4f09a9904b51b77c268dd79f373e109ad042d062b402740e1a0731d6093af39a7238e4260cb535eb43609397203a1a95826634ab50982109387410554f782695b71c07f740948f942b39b30268a199fe2cc009582b935e8e4424bda43c2266008facc8159924824d48fb42ab87090d619fa0e06824e34b60a10730925eef3ebcd0c25078eb6a94e9093acfab1045b825045d8b9c5b808df3f4c153ab423791d3b2d6e808f1484e583ec823ba1d9f254a709090899740cb4241deed8cb2e0091e9b5cd17be02446433eef9bf0930cfd4566c50247351220024608cd770841468022e55005d768c08c941439442ac2322cfdb3323708d14d1a32eed42358848f2b34e08d3d3c6e717a423870ec8a360008d83ccac0df3023b63e61d6a4f090bdbce8c890421fb688ff7907089cd56e4d7efc2216b502d2f680893073cbfb358223cd1b10902308a2d3f7a1c02c22330408fc4fe08ae31c7276cc42263406a30e3308c2d413e94da4230322b49ea82085242a162f774218353c3b0476085b4d09af5a8021d5de70714fc08636e804b0c64220ac7e6d364108661a46f7941c222dde554ea280873c0d3eb46fc224980b782dac087cac78d33a982241715d52025080b886fc9cc8420429bdbe580508130250fc8b0c205af09fa2cb50829809edf09f02072dc068bb4108398c352a8be4209dc672e541f0845de09ca959020bc9bd2f4c65084f0d7994213420c4a02e7352b07d4b93ebdc9341ef69bcdc5c2607dc30261d0e801f173cacf694b07e4a03dc74e101f515ec936e6307f8c47075b1181fac5351f9b8108084faf84f35820045565fe8ee0822dc6040a0e02044a6585401e08348ace5e864420820c33fd45c07b5123f18044c1e78ea628f11607b6c281c629c01e9b0cb31849607c59c29a0d3dc1eb3b10edb03607cb9d47f3f5701ec57d45bb29707ce0a024bdce81ed7acea4752107d655c13af8181ee60b1962fd307e50e1a78905c1f3f8b449e86b0768e794de260c1db527ea8c36e076fab11eb4e601defed496c3250770240e4aae7c1e215ae21c5980770d52cd928741e60a67810990079f10bff86fc01e317a8c6677e07b120016b0bec1e1e5a8d8996607bd5a0effa0201e8006c47b43e07ac6ef519f7e41c98b80665b0c071b3e1ba052741cceaa2298b5207190cbd3670601cffe00069e5e071a6b0a9faca01d2aa1ade990e071e655be2f9881d1c79a4a2fbf072c7de5e35f081d4752b0efe770743b2546dac901d3527d5417ff0758de1592fcbc1d189cddf2e340769247bc970f81d1d6e572904506d48afdafc0501adf5559e9abc06f0ae2f65cc481b1b5768c1a3d06ffc6b1fefa9c1b59a4913cd26070f3cc770cf3c1b9c02d3b3bdf071a954d2704fc1bac0b537a3c0072466faf3e4481c1b9d0f7dfef07274c85a329101c500401ba9870720fce0671bb01c7eac29d6b37071fe5443ec2481cbe55e2ce907067216e4854a201a40d82159c2b06891a741939fc1a44b4f848d950692306d15d8881a53146d80bf7069fe8cb335bd81a6b449180ce106ad01ed28012c1a57f759a335606b9a08b9a5d981aa1e969043b006c36314273c141abc3e281905306cc6c5a04eae81ae53018c595e06dc77b9f3170c1af2174c5ad5206f0418b17d99c1b7fab0021a49064e979ae52da818c6c3c10f02f06623db25a238018da38a01d9c7066e0d3f6ee4d0190ae3f1cd11a066fe594ce4394196958fa36e8c067b4a8807b86819f4bad837c3b06715757330d641a0a91b0bf52f0664ebf55daa981a10a5d9e2b970665c641d0785419dfc64dd233306855914ab222c19f763404707006915c9fe45e9c19fdc47f9e4fe06967b8c61ae9c1a4b4c81ccaf00692bbe842e66c17a0cabb44fe905c97f34e02aac17d65bb51f19405e25bac7cfd981809104ce651e05f129832157d0182cb32cc690106000bea8ae46c1839a6be86ccc060fb476e86fa817ff09b238541062463791ee1c81866dbec111f40632f739701528187c9d1245fd4063d681b34f74018a672579e362063ea50fadb97818dff5c6fd340062c1fdd61651c1927584a4990a063dc371b66134194f7f2d77cc7063d9eef0fbfa4196ccd08fcfbc057b743aeffa4c1644ac40cd106057deb85c8cac8161842a07e2bd0588644b69da7c16891b3fb85c6059097ac06a9fc16a6c68fad716059829e0c1f13c16c18a023080c05a05074557e0816dcfc3e9fad805967a95808a50171b5ed384b8705bb77ec1919a817481abe5bde505c9b3d2991154176e4f137676905d5aa9e24242c177ce73ef88aa05e0369e985674174251c93ca7d05f0f40a52361c17bfb8b5f207605fd192c515da017d3388b1e3db06072ddec591bc17e23f71bdf4e0531bd65e5cd94148eca6ce91990518f5bc5e651414c9bed88d33e053009f8da2ae014f5d7aecd37b052f329e9a444015186ea415bbd052eb6d293aa0415287f9d8dfed05325c781529d4153166f75b4f20524ea9f41eb3815538607a8794054a725f15e2e8155d3f7f872bc0555a3f9d5c4001567f27cac47f0561ebfdaa508815748738d9163056fdf41cb391415387d6eb6eb705837a5d151e4815cb88828e4500590748cd5e06415f08e6fc747805a1c441d0c7f4165d73f80080f05b0ed31fe8548167ebcb5bc698059ce653372e6416ab7fcd9ca9205bb779638129416c95c0330e8404c6381b0926f01326893501ae604bb323b1855dc1355b564cb8a504ca7ec925b40812ca88723dcbb04d294a93cc758133bb3a18f4db04d8ec23859f58133118234600504defda3dd0fec133edba71188304ddc2d7a1d9c413552bcf18aac04dcd4e8325d5c130e379a2d9eb04e269335d247c13c5b5130b23504e788ef94017c13f038ff3efa804f31ce97bedf4140b068e1ab620504310d75388414151f3be40b204f148808b1374143a5f4b3f3b00522d183dae89414675369300420525a8f1eb050814a2cec710f2b0523d04c8dfa3014cac77f4ec1a0524a0ba39b670144a3e6464e0705357ae9aec20414dabd14cae120541b192c7834414da38032085905487b3544755415042a0c59966043a9aa58fad6c10d9e2de429b7041ca6f9fa3de010ef93483ad640448beae0801d810f4b4a5980ea044d25a91c518411025b81623a6045223c3acdfdc11114634e7ed30455808fd5cf3c111a2088e4fdd045a02c343a61c10978b1826cd70466b73b88464c116242f955849046e91c44b47cc1183e0b828ec30476dac5b68a2411a6716dc40e5047ef9b3881fcc11c71fcec4ab80486e0e8a2cee0115887e21a3c1049158f1d3f27c120a6dd4a3dbf04977cad756fc81220b11baaa8b049d67646fcb5c1233e32c1b32f04a02825eb1fb0123acf91eb02b047b51e600f724126151811366604ab3951fda43c12714e083632904aebf51f41df812854c248d02904b29394e7eb0c129a6eaf07cd204b67100bf4e4412080322bde9604bfc47db3603012e82c082edc604bf13f6837ca013060e07f1ab804c2b8553567c81326e5f601a4104c3de443e2c981346062675768036a5ed4f60fd40e8c8011c9d6203ab4d8f0e69f80e83645c43e7403b4c40a1f9cfc0ea8b73226bab03b233d66a6da40ee33e2afd15203b04a9cdb7b7c0f0dcd42c80e003b7e326d9cea40e585f213031c03ca117692cdc00f0c01881baa203d1f5310c10c40f13ac8fdd57403d2ab35d686f00f3efcf2ab32f03cb82c2ad4e100f6650d44666503c8d4632982500f6f557995ec8039cf54f8918840f73c66d56cfb03e1b94630c5740f6148751ab2303e95df49abd940f6d3bb71eb4603e967360099b80f9133659ad1203e3ffbfede6240fbdc14e2800203b0d75696f4f80ff6ca3a44ced03f8a73216e9fc10091e92757d804041d9cf7f968100b586776695040ed62a883c901009417321898041158d2e78f4410167248bcf7403d9d606801348105ae0d585e9b04166f5d8165ac107e31c667b9d04187bad8b894810a008948dede041cd44f1b4e2c10bd670886a9c042dae527aa3f40fd802ffbdd74043e7b5258264410e80b43eb6c9043bad275aecec11001767f1ea4043d2135c7699010febcdb623bc04455a84961bd811078ccbcbb0003fe34058e42781147e5fe3aef6044facf94aacfc113be1403bc2b0454b10793ab481152cd0c5506e0453e3f276306c0ba2a63b73d6e02e384ac3e5d000ba97e683292b02a77df1c90c200bca3e3d3544702ed8c8192a4a80bcbcc4fbe63302f018a0043b700bcb1252ce30902f320a2bfc82c0bca542d041b202f559fa314b000bcc348e3ca2d02f8cbd1c8b1540bd125e66bd8302fb55397bcce80ac953880ced00305cbfba212200c032c386350f030833f34ad5b80c0fc7c64b649030bb3baea4b7c0c1fc5c056142030fc847dee46c0c319508f638603142dfd5ad4000c4676dbe69180317bc2f19d80c0b55a3c6fc4a503229e1dc4f0840c867cda61909032450c3bb245c0c9229e1d2123032645d0b614f80c9e0ce84dc6a0327a213ac93200ca47ec85cc9803297cd30b11980caeac6a53f1c032ac400da82240bab8461e901d03344eba2e08e80cdb28cb6ad3d033524deaf79f40ce127be6b6fb03371528c0a2ec0ce9c28b99bd80339a7d636547c0cf36a3adb5a5033c9021f5cf240cfd44124200b02fdfeefda49f80d260949e8f740349965b6accc40d27951b8a3ca034b5fd2df4d440d2c5733802e5034e4b204999480d358164e13910350df17f468d80d368d4c66bd80302ce5e6247480d6d79e468c920362a127b74fb80d78ba607a97f03667bf6a7acb00d8a7504464d3036b8f884984e00d9f93376e72f0370ffb35df4340db58c06582e903217ca92bfbec0df846d48a95b038468aafb61c40e06a55cfe0cc0384fd144d527c0e17aa9bc65de0386183299fbc40e285982964df0385caaa0206680e2e3503bf37603359d7d6b7d640e64c7e865d240392d8b5a77ef80e68d452cacf2039569738b21900e70ec3f8c573039acd52a404580e7254421eadf03a056efebc1240d14abda3d20103b22afda159580eacb70d59e0903b1cf8963fb100eae4cb5aee0803b2e3b34c71d80ec045ac4cd7d03b050fdcfa47c0ec996194d4860353dde66d47100789e83b2dcb701e38aa91a6298077e7711d572401e0f332d41a3c0796755f8885101e3976a287924078605c24510601e66dff9765dc07a10b85628fd01e4bca672010807996321f24ff01eb57a047604c07a6252e9090901e7b58290733007b34092b5fba01ee71d5bd2cd00656d144c903301f3640f360bec07df01272c76101f5126df7ca6407cc67eb8b82601f7c8aee6932407e0b584e46e701f4279a34691c07da382ab328b01fb555cec5b9007de7daa4037101f6b8155190d007ecd6702606301fa068ef5d6a407d6e67fab94b01fa159ea16780068109f51e09c01fefe39d6345807fd5f6b270790203e60d44c4640804a14d4354f01fed934ffa9a0080f65a29bb700204049c01785007fe3d73d74c70203048cea2740081d9dcd0bb380202e33792c480080ca0d92065e020856085b9db40818b4e969a940203ffbb178d9c082569952bbdf01aeec5efeec3808326e099d79702100491a13c60084d2694be97c020e22ab300ac40839f357f1a9e02133aeacbe6040840d997ebc15020e3372558aa8084b47ba7902102112bd2de80dc08333d1de4d4302120d1c73fd60084c546659643020e32e46b9dac06e389c0a7c1b021c87cddd8984085dd6f60969a02180355ffc6d40875d135f7776021aef2c9bdab00867d15d759cd021fe763eabc38087b548f82207021cad5d82d790088bb6ba73b820223afaf3b9304087e09abc8b460226220d87108406fb2655495d0022d7689543afc08c010d66223b0234db204af54808be90040e56e0230ba63b0ac8808d9191ec6d4a02325dbd01e32408c85451159290237804572a54008da2825fa0760236f1110c3e5408f2790f924c0023beb195f8608075d9c4fcec7e0248edc2efac9c091cfb1379368024572fd33f3e8092a133a82e670249be58ee4bf4091b4a94940b3024c2856b1b45c092f22c2fb1170247fa98e18b1409362fd9fc8f9024d8947ad769409246b17f37d801ebdffd3ba5d009615adf84695025285e425c938095e9d7d53c590257670963b0c80947433a1583502572e532b69f4095c440a0b033025112c8a3eefc0958bdf29fcde0255f338e445340941f0602ba2402562312593cd00792309d28848025c425f907d50098113b0ca68902615019bfdd5c098419331e98c02619e6485e9800984cfe4570f602623dda81c760098c5f48f7510026345f3bc8c480995dcd757f3402662816caefc408055d9c8755802736dc28f13e409cbd47c4aebb0273f8be597d9c09d2aae9727730274a306fb89dc09d8ff32163580275c438228fc409da45371ce3c0277749920f6f409ddf50760eb10279bdb59ab914082765e169ea50286e4bb6fffe00a1a122c6fd54028554c5c3749c0a1b6319433640286bef8947f6c0a22c0f0cee6202891da71d4b180a296ab30f10c028bb0535620080a3159cc77ca30215e2bed1a7e40a6d18f09eb02029c4b36f711bc0a6ce55022cb8029c0c0fa77a740a6f7bcb3e87a029c3f299a07c00a7067d149598029bad986f2ab00a70d8801218c029bd38d7b472808cb8188bf65202a838466053640aa1f087b85bd02a62af1b94bb40a9f04eecdd7202a72fa2ca77440aa695987c04802a97699604d140ab179adab36e02aca0508e380008dc82a9809c702bdff66204b3c0aff3e240fdf802bf55ba8febe00b065e7f8f02702c1af51b207300b0db91f4226402c38fc0c5e5c00b1501424654c02c6307f20ee1c0b1f615d2ba9f0258b99e4ed0a40b5eabdf7e11e02d8955a7211b00b60dddfb28fe02d9214e6edff40b630a98e0cd402db3f4013f4a40b713107b0ac002de02950ce3d409c7f409a8f0a02ed804805c2d80bba943e08b1502edad3b0693100bb7a6c9c6afc02eda36da2dbb80bb51eeebe91202eeed3a40fb300bbb9d2165e30027f239e944c7c0bfe068c6add102fe4a6e3734840bfefc31b3e9602ff4908f3a8a40bfb00b5d5db40300996f538a840c05f12152f5b0303954e7233200a3c81daa6d04031631653bd7180c5c39aec0c7b0317904f10dd980c5e0919ffbbe03191b402b64500c6bd9669b3cd031c6199f625a80ab9d53a0c6b303304bb3dcc3580cc1f2ced2d62033160a465dea40cce25b24ff2e0333abde634ce00cd5e1482bac80338928e372b280b1a0fb15ffb0034c6d17a7b7440d2e278bdcb86034c02ba6f39100d2f2d8a6477d034be263cb55680d31cc1101d86034eb49f259d900b77d319d81f4036145890568680d843321e513303620a181404e40d8ceb2d0afd2036349a09e9e340d941988b79fa036707dfdd71d40be2147d8ed58037a46e313664c0de4b1f2ac35503791eccc0677c0de860a434ccb037c07e50c16f80dfcb92adcbf9031dc62c0317780e53a0eb0368b0396e9e104ce480e6528c8ec1e8039af0048eeed40e79e4157845003a225ae020ca40cfa6686c46ae03b6af7b57ba600edd76cfbfc9e03b8bd590571e80eeac49e2f13f03bd19875e2b1c0d3aa89c4217103d37c2d091e440f4fd21c27c5c03d522d369be300f56e5073783603d6e70131f2040dd1e659e922903ea5dffa46bf80fa96dc73354a03eb605f547f200fb5987f3db5703f0599326f1ac0e450f02b82490407e5b832dbd4102a673e2e380040e5d3db2043010459ad2711620414959e769dd00ed30a3dea662042d9eb4b96f0810c1c52bbff4204345098b8762c10e1b8b053285043cfae49536500f8e026a9a8e00455829f6f6b38115f0cd900d2b04591242e0bb1011674180da01d040b5901efac9811b8fd329022004706451e11d4411cf87c1fe30e0478f70783890010b65df6728bb0490cedf1ffa64124f1c0dafc20049733a509b91010f72001cc8e204b20f798ae8d412e1bdf4b875c04bee5b96750981316c03f005ea0471d57a1745941399d01fa148204ea1e543b796413bb5dc962c6a04f06db4978204128749b139464050cd23bd65e3c144346e607bc5051722853ecdfc134dce7f056cd052fe6e96616bc14c80a51656f905370ddff1ca2813e3bb2379d9a0557f52629bfac1585ab5f8f294056cb8fa985e2814c2ed437f385058e90df0637e8166158a0ecd4f05a0eca568c2601597b7828c1f805c4244cd0d59017335c554e40505d3b48be77b2c166905c4653eb05f2dd32ad64f817e41ffee935105ce1f55367698187582d2ecfcc062939490d0fc817fc6dddb5acc0656b9d610ab981997743c3fbf106769631162f7c1967c1edac0ab06a10d0c9db7881ac0e1f70971d069048dbb5455c1b678990feedd06e69f117451b41b241da4961d5071442e67347181bfccf1bfb169074aec95ae10181d8b0c3e0de51075a9a4af958241e85e2190006007bc35347da7101ed1602236e2a07f25da0c914e81fad63f7264ea0830f8e0d64c14209fb8d5b89320874b7d68ffcd8226d786882cfb08a89591d2493c23da0bda2a0310906e6ea729ef42533a436a19f0095ff284ce713826977b42f74ad09c23f932fad88284df19b7dac00a3fb956a630c82a5cd073c4ee60ac95375c6f7d02c36e5578a78a0b69fdf63eabfc2e9c42355a7210c1245eb96eba431ab3e2ca24900cd5d8987e793c3534f357f1b8d0dbb29136b489c3908b98381dfb0edb9661d9eae03e2389ff810dd103805706590084423dbac7787011fb7535f32bac4c28a1dd234251448eccabfb0245720521d3657417889f096b772c66eb427286fa21c8e0318fda79481235007c9a18259b2888890944b7cf99843336a3debb63c3a0f1a0507d673b383b
theorem c45 : lev 0x1000031af0c2a2293 9 1919 (full 200 v44) (full 200 v44) v45=true:=by rw [← ShrincsGolfCandidate.Match.Cost.Folded.same]; decide +kernel
end A156.Tilt
end
section
set_option Elab.async false
namespace A156.Tilt
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
open Shp
def J : ℕ → Jn
 | 0=>⟨6,7695,0x1298ea8bd38a62176297dfcec7b536980,272540745521928,272540745521953,0xfffffc2080b5b4b0,0x10000000001e00367,0x1189c236dcef5f271,0x150daed9a4f52bce3⟩
 | 1=>⟨6,7894,0x1524cb20a4ac1e9e5074f873f7b7653b0,317337543125187,317337543125212,0xfffffb7d88763598,0x100000000028ac755,0x11afb5ecd3f126913,0x14bb217f71de9ae72⟩
 | 2=>⟨5,6953,0x108a8b469eb29149b194401a939b8bdb0,236368619703045,236368619703070,0xfffff94831503954,0x10000000002d21abd,0x1165c998cdb5bd083,0x156b1dc4d292dd607⟩
 | 4=>⟨6,6504,0x1524cb20a4ac1e9e5074f873f7b7653b0,317337543125187,317337543125212,0xfffffb7d88763598,0x100000000028ac755,0x10a1a0407a5eba517,0x137e8d785761d5c39⟩
 | 5=>⟨6,6504,0x1524cb20a4ac1e9e5074f873f7b7653b0,317337543125187,317337543125212,0xfffffb7d88763598,0x100000000028ac755,0x10b6558cfbe1f8073,0x1396d35ba904ca274⟩
 | _=>⟨6,6504,0x1524cb20a4ac1e9e5074f873f7b7653b0,317337543125187,317337543125212,0xfffffb7d88763598,0x100000000028ac755,0x10c98258b10d67e93,0x13ad4d2cf867d87c0⟩
end A156.Tilt
end


