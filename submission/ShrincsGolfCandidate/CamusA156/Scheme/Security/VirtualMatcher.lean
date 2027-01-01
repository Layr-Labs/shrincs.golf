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
  v.toNat%2^120 + v.toNat/2^128 % 2^64 % 150 * 2^120:=by
 rw [project,BitVec.toNat_ofNat]
 apply Nat.mod_eq_of_lt
 have:=Nat.mod_lt v.toNat (show 0 < 2^120 by decide)
 have:=Nat.mod_lt (v.toNat/2^128%2^64) (show 0 < 150 by decide)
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
    refine card_le_card_of_injOn (fun v=>(v.toNat / 2 ^ 120 % 2 ^ 8,v.toNat / 2 ^ 128 % 2 ^ 64 / 150,v.toNat / 2 ^ 192)) (fun v _ => ?_) fun v hv w hw e => ?_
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
theorem fee_s0_0 : fee 6 8029 996729 0x1000000000000003d7a7c90000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 6 8029 996728 1006320 4074 586 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_0)) _).trans ?_
 norm_num
theorem fee_s0_1 : fee 9 2126 8029 0x100000000000000044f7c40000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 9 2126 8028 23593 3770 53 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_1)) _).trans ?_
 norm_num
theorem fee_s0_2 : fee 9 1141 2126 0x100000000000000013dd790000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 9 1141 2125 12558 3499 45 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_2)) _).trans ?_
 norm_num
theorem fee_s0_3 : fee 7 435 1141 0x100000000000000002e3290000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 7 435 1140 23874 3416 53 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_3)) _).trans ?_
 norm_num
theorem fee_s0_4 : fee 6 207 435 0x100000000000000000a7610000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 6 207 434 25273 3193 54 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_4)) _).trans ?_
 norm_num
theorem fee_s0_5 : fee 6 155 207 0x1000000000000000005dd90000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 6 155 206 18697 2874 49 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_5)) _).trans ?_
 norm_num
theorem fee_s0_6 : fee 4 76 155 0x10000000000000000016900000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 76 154 43304 3166 66 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_6)) _).trans ?_
 norm_num
theorem fee_s0_z76 : fee 0 9 76 0x510000000000000000001:=by
 unfold fee
 rw [no_bits 9 76 (by decide)]
 norm_num
theorem fee_s1_0 : fee 6 7748 927075 0x400000000000039402100000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 6 7748 927074 1005637 4072 585 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_0)) _).trans ?_
 norm_num
theorem fee_s1_1 : fee 9 2096 7748 0x400000000000004309000000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 9 2096 7747 23612 3750 53 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_1)) _).trans ?_
 norm_num
theorem fee_s1_2 : fee 9 1140 2096 0x4000000000000013d4900000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 9 1140 2095 12763 3466 45 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_2)) _).trans ?_
 norm_num
theorem fee_s1_3 : fee 7 439 1140 0x4000000000000002f0d10000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 7 439 1139 24632 3391 53 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_3)) _).trans ?_
 norm_num
theorem fee_s1_4 : fee 6 211 439 0x4000000000000000ade90000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 6 211 438 26247 3175 54 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_4)) _).trans ?_
 norm_num
theorem fee_s1_5 : fee 5 117 211 0x400000000000000035790000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 5 117 210 31734 3055 58 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_5)) _).trans ?_
 norm_num
theorem fee_s1_6 : fee 4 72 117 0x400000000000000014400000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 72 116 41010 3050 64 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_6)) _).trans ?_
 norm_num
theorem fee_s1_7 : fee 4 63 72 0x40000000000000000f810000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 63 71 35399 2838 61 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_7)) _).trans ?_
 norm_num
theorem fee_s1_z63 : fee 0 9 63 0x510000000000000000001:=by
 unfold fee
 rw [no_bits 9 63 (by decide)]
 norm_num
theorem fee_s1_z72 : fee 0 9 72 0x510000000000000000001:=by
 unfold fee
 rw [no_bits 9 72 (by decide)]
 norm_num
theorem fee_s2_0 : fee 5 6844 1447367 0x2000000000002caba100000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 5 6844 1447366 2012216 4080 1103 51 (checker _ _ _ _ _ _ _ MatchCheck.s2_0)) _).trans ?_
 norm_num
theorem fee_s2_1 : fee 9 1981 6844 0x20000000000003be1890000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 9 1981 6843 22600 3716 52 51 (checker _ _ _ _ _ _ _ MatchCheck.s2_1)) _).trans ?_
 norm_num
theorem fee_s2_2 : fee 8 792 1981 0x20000000000000992400000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 8 792 1980 20068 3470 50 51 (checker _ _ _ _ _ _ _ MatchCheck.s2_2)) _).trans ?_
 norm_num
theorem fee_s2_3 : fee 7 378 792 0x2000000000000022e240000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 7 378 791 21413 3253 51 51 (checker _ _ _ _ _ _ _ MatchCheck.s2_3)) _).trans ?_
 norm_num
theorem fee_s2_4 : fee 7 280 378 0x20000000000000132400000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 7 280 377 15756 2946 47 51 (checker _ _ _ _ _ _ _ MatchCheck.s2_4)) _).trans ?_
 norm_num
theorem fee_s2_5 : fee 5 132 280 0x20000000000000044100000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 5 132 279 36358 3160 61 51 (checker _ _ _ _ _ _ _ MatchCheck.s2_5)) _).trans ?_
 norm_num
theorem fee_s2_6 : fee 4 77 132 0x20000000000000017290000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 77 131 44201 3097 66 51 (checker _ _ _ _ _ _ _ MatchCheck.s2_6)) _).trans ?_
 norm_num
theorem fee_s2_z77 : fee 0 9 77 0x510000000000000000001:=by
 unfold fee
 rw [no_bits 9 77 (by decide)]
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
theorem fee_s4_0 : fee 6 6384 629103 0x800000000000000026de1000000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 6 6384 629102 787053 4069 471 33 (checker _ _ _ _ _ _ _ MatchCheck.s4_0)) _).trans ?_
 norm_num
theorem fee_s4_1 : fee 9 1902 6384 0x100000000000000003733440000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 9 1902 6383 20830 3746 51 36 (checker _ _ _ _ _ _ _ MatchCheck.s4_1)) _).trans ?_
 norm_num
theorem fee_s4_2 : fee 9 1080 1902 0x1000000000000000011cc400000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 9 1080 1901 11730 3491 44 36 (checker _ _ _ _ _ _ _ MatchCheck.s4_2)) _).trans ?_
 norm_num
theorem fee_s4_3 : fee 4 156 1080 0x10000000000000000005f100000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 156 1079 91286 3702 95 36 (checker _ _ _ _ _ _ _ MatchCheck.s4_3)) _).trans ?_
 norm_num
theorem fee_s4_4 : fee 4 75 156 0x100000000000000000015f90000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 75 155 42568 3171 65 36 (checker _ _ _ _ _ _ _ MatchCheck.s4_4)) _).trans ?_
 norm_num
theorem fee_s4_z75 : fee 0 33 75 0x4410000000000000000001:=by
 unfold fee
 rw [no_bits 33 75 (by decide)]
 norm_num
theorem fee_s4_z1080 : fee 0 33 1080 0x4410000000000000000001:=by
 unfold fee
 rw [no_bits 33 1080 (by decide)]
 norm_num
theorem fee_s4_z156 : fee 0 33 156 0x4410000000000000000001:=by
 unfold fee
 rw [no_bits 33 156 (by decide)]
 norm_num
def s0 : Shp := .tip 9
theorem s0_ok : Priced s0 0:=leaf 9
def s1 : Shp := .join 0 76 s0 s0
theorem s1_ok : Priced s1 0x510000000000000000001 :=
 join s0_ok s0_ok fee_s0_z76 rfl rfl (by decide) (by decide) (by decide)
def s2 : Shp := .join 4 155 s1 s1
theorem s2_ok : Priced s2 0x10000000000000000017320000000000000000002 :=
 join s1_ok s1_ok fee_s0_6 rfl rfl (by decide) (by decide) (by decide)
def s3 : Shp := .join 6 207 s2 s2
theorem s3_ok : Priced s3 0x3000000000000000008c3d0000000000000000004 :=
 join s2_ok s2_ok fee_s0_5 rfl rfl (by decide) (by decide) (by decide)
def s4 : Shp := .join 6 435 s3 s3
theorem s4_ok : Priced s4 0x700000000000000001bfdb0000000000000000008 :=
 join s3_ok s3_ok fee_s0_4 rfl rfl (by decide) (by decide) (by decide)
def s5 : Shp := .join 7 1141 s4 s4
theorem s5_ok : Priced s5 0xf0000000000000000662df0000000000000000010 :=
 join s4_ok s4_ok fee_s0_3 rfl rfl (by decide) (by decide) (by decide)
def s6 : Shp := .join 9 2126 s5 s5
theorem s6_ok : Priced s6 0x1f00000000000000020a3370000000000000000020 :=
 join s5_ok s5_ok fee_s0_2 rfl rfl (by decide) (by decide) (by decide)
def s7 : Shp := .join 9 8029 s6 s6
theorem s7_ok : Priced s7 0x3f000000000000000863e320000000000000000040 :=
 join s6_ok s6_ok fee_s0_1 rfl rfl (by decide) (by decide) (by decide)
def s8 : Shp := .join 6 996729 s7 s7
theorem s8_ok : Priced s8 0x7f000000000000004e4242d0000000000000000080 :=
 join s7_ok s7_ok fee_s0_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_0 : shape (Frozen.htShape 0)=s8:=by rfl
theorem price_0 : Priced (shape (Frozen.htShape 0)) 0x7f000000000000004e4242d0000000000000000080:=by
 rw [exact_0]
 exact s8_ok
theorem ideal_0 : fail (Frozen.htShape 0) ≤ 1/2^33 :=
 bound price_0 (by norm_num)
def s9 : Shp := .join 0 63 s0 s0
theorem s9_ok : Priced s9 0x510000000000000000001 :=
 join s0_ok s0_ok fee_s1_z63 rfl rfl (by decide) (by decide) (by decide)
def s10 : Shp := .join 4 72 s9 s9
theorem s10_ok : Priced s10 0x400000000000000010230000000000000000002 :=
 join s9_ok s9_ok fee_s1_7 rfl rfl (by decide) (by decide) (by decide)
def s11 : Shp := .join 4 117 s10 s10
theorem s11_ok : Priced s11 0xc00000000000000034860000000000000000004 :=
 join s10_ok s10_ok fee_s1_6 rfl rfl (by decide) (by decide) (by decide)
def s12 : Shp := .join 5 211 s11 s11
theorem s12_ok : Priced s12 0x1c0000000000000009e850000000000000000008 :=
 join s11_ok s11_ok fee_s1_5 rfl rfl (by decide) (by decide) (by decide)
def s13 : Shp := .join 6 439 s12 s12
theorem s13_ok : Priced s13 0x3c000000000000001eaf30000000000000000010 :=
 join s12_ok s12_ok fee_s1_4 rfl rfl (by decide) (by decide) (by decide)
def s14 : Shp := .join 7 1140 s13 s13
theorem s14_ok : Priced s14 0x7c000000000000006c6b70000000000000000020 :=
 join s13_ok s13_ok fee_s1_3 rfl rfl (by decide) (by decide) (by decide)
def s15 : Shp := .join 9 2096 s14 s14
theorem s15_ok : Priced s15 0xfc00000000000002161fe0000000000000000040 :=
 join s14_ok s14_ok fee_s1_2 rfl rfl (by decide) (by decide) (by decide)
def s16 : Shp := .join 9 7748 s15 s15
theorem s16_ok : Priced s16 0x1fc000000000000085ccfc0000000000000000080 :=
 join s15_ok s15_ok fee_s1_1 rfl rfl (by decide) (by decide) (by decide)
def s17 : Shp := .join 0 72 s0 s0
theorem s17_ok : Priced s17 0x510000000000000000001 :=
 join s0_ok s0_ok fee_s1_z72 rfl rfl (by decide) (by decide) (by decide)
def s18 : Shp := .join 4 117 s17 s17
theorem s18_ok : Priced s18 0x400000000000000014e20000000000000000002 :=
 join s17_ok s17_ok fee_s1_6 rfl rfl (by decide) (by decide) (by decide)
def s19 : Shp := .join 5 211 s18 s18
theorem s19_ok : Priced s19 0xc0000000000000005f3d0000000000000000004 :=
 join s18_ok s18_ok fee_s1_5 rfl rfl (by decide) (by decide) (by decide)
def s20 : Shp := .join 6 439 s19 s19
theorem s20_ok : Priced s20 0x1c0000000000000016c630000000000000000008 :=
 join s19_ok s19_ok fee_s1_4 rfl rfl (by decide) (by decide) (by decide)
def s21 : Shp := .join 7 1140 s13 s20
theorem s21_ok : Priced s21 0x5c00000000000000648270000000000000000018 :=
 join s13_ok s20_ok fee_s1_3 rfl rfl (by decide) (by decide) (by decide)
def s22 : Shp := .join 9 2096 s14 s21
theorem s22_ok : Priced s22 0xdc000000000000020e36e0000000000000000038 :=
 join s14_ok s21_ok fee_s1_2 rfl rfl (by decide) (by decide) (by decide)
def s23 : Shp := .join 9 7748 s15 s22
theorem s23_ok : Priced s23 0x1dc0000000000000854e6c0000000000000000078 :=
 join s15_ok s22_ok fee_s1_1 rfl rfl (by decide) (by decide) (by decide)
def s24 : Shp := .join 6 927075 s16 s23
theorem s24_ok : Priced s24 0x3dc00000000000049f1d7800000000000000000f8 :=
 join s16_ok s23_ok fee_s1_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_1 : shape (Frozen.htShape 1)=s24:=by rfl
theorem price_1 : Priced (shape (Frozen.htShape 1)) 0x3dc00000000000049f1d7800000000000000000f8:=by
 rw [exact_1]
 exact s24_ok
theorem ideal_1 : fail (Frozen.htShape 1) ≤ 1/2^38 :=
 bound price_1 (by norm_num)
def s25 : Shp := .join 0 77 s0 s0
theorem s25_ok : Priced s25 0x510000000000000000001 :=
 join s0_ok s0_ok fee_s2_z77 rfl rfl (by decide) (by decide) (by decide)
def s26 : Shp := .join 4 132 s25 s25
theorem s26_ok : Priced s26 0x20000000000000017cb0000000000000000002 :=
 join s25_ok s25_ok fee_s2_6 rfl rfl (by decide) (by decide) (by decide)
def s27 : Shp := .join 5 280 s26 s26
theorem s27_ok : Priced s27 0x60000000000000073a60000000000000000004 :=
 join s26_ok s26_ok fee_s2_5 rfl rfl (by decide) (by decide) (by decide)
def s28 : Shp := .join 7 378 s27 s27
theorem s28_ok : Priced s28 0xe00000000000002198c0000000000000000008 :=
 join s27_ok s27_ok fee_s2_4 rfl rfl (by decide) (by decide) (by decide)
def s29 : Shp := .join 7 792 s28 s28
theorem s29_ok : Priced s29 0x1e00000000000006613c0000000000000000010 :=
 join s28_ok s28_ok fee_s2_3 rfl rfl (by decide) (by decide) (by decide)
def s30 : Shp := .join 8 1981 s29 s29
theorem s30_ok : Priced s30 0x3e0000000000001654b80000000000000000020 :=
 join s29_ok s29_ok fee_s2_2 rfl rfl (by decide) (by decide) (by decide)
def s31 : Shp := .join 9 6844 s30 s30
theorem s31_ok : Priced s31 0x7e000000000000688af90000000000000000040 :=
 join s30_ok s30_ok fee_s2_1 rfl rfl (by decide) (by decide) (by decide)
def s32 : Shp := .join 5 1447367 s31 s31
theorem s32_ok : Priced s32 0xfe0000000000039bd0020000000000000000080 :=
 join s31_ok s31_ok fee_s2_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_2 : shape (Frozen.htShape 2)=s32:=by rfl
theorem price_2 : Priced (shape (Frozen.htShape 2)) 0xfe0000000000039bd0020000000000000000080:=by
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
def s53 : Shp := .join 0 1080 s52 s52
theorem s53_ok : Priced s53 0x4410000000000000000001 :=
 join s52_ok s52_ok fee_s4_z1080 rfl rfl (by decide) (by decide) (by decide)
def s54 : Shp := .join 9 1902 s53 s53
theorem s54_ok : Priced s54 0x1000000000000000011d4c20000000000000000002 :=
 join s53_ok s53_ok fee_s4_2 rfl rfl (by decide) (by decide) (by decide)
def s55 : Shp := .join 9 6384 s54 s54
theorem s55_ok : Priced s55 0x300000000000000005adcc80000000000000000004 :=
 join s54_ok s54_ok fee_s4_1 rfl rfl (by decide) (by decide) (by decide)
def s56 : Shp := .join 6 629103 s55 s55
theorem s56_ok : Priced s56 0xe0000000000000003239a900000000000000000008 :=
 join s55_ok s55_ok fee_s4_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_4 : shape (Frozen.ownerShape 4)=s56:=by rfl
theorem price_4 : Priced (shape (Frozen.ownerShape 4)) 0xe0000000000000003239a900000000000000000008:=by
 rw [exact_4]
 exact s56_ok
theorem ideal_4 : fail (Frozen.ownerShape 4) ≤ 1/2^32 :=
 bound price_4 (by norm_num)
def s57 : Shp := .join 0 156 s52 s52
theorem s57_ok : Priced s57 0x4410000000000000000001 :=
 join s52_ok s52_ok fee_s4_z156 rfl rfl (by decide) (by decide) (by decide)
def s58 : Shp := .join 4 1080 s57 s57
theorem s58_ok : Priced s58 0x100000000000000000067920000000000000000002 :=
 join s57_ok s57_ok fee_s4_3 rfl rfl (by decide) (by decide) (by decide)
def s59 : Shp := .join 9 1902 s58 s58
theorem s59_ok : Priced s59 0x30000000000000000129b640000000000000000004 :=
 join s58_ok s58_ok fee_s4_2 rfl rfl (by decide) (by decide) (by decide)
def s60 : Shp := .join 9 6384 s59 s59
theorem s60_ok : Priced s60 0x700000000000000005c6a0c0000000000000000008 :=
 join s59_ok s59_ok fee_s4_1 rfl rfl (by decide) (by decide) (by decide)
def s61 : Shp := .join 6 629103 s60 s60
theorem s61_ok : Priced s61 0x16000000000000000326b5180000000000000000010 :=
 join s60_ok s60_ok fee_s4_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_5 : shape (Frozen.ownerShape 5)=s61:=by rfl
theorem price_5 : Priced (shape (Frozen.ownerShape 5)) 0x16000000000000000326b5180000000000000000010:=by
 rw [exact_5]
 exact s61_ok
theorem ideal_5 : fail (Frozen.ownerShape 5) ≤ 1/2^31 :=
 bound price_5 (by norm_num)
def s62 : Shp := .join 0 75 s52 s52
theorem s62_ok : Priced s62 0x4410000000000000000001 :=
 join s52_ok s52_ok fee_s4_z75 rfl rfl (by decide) (by decide) (by decide)
def s63 : Shp := .join 4 156 s62 s62
theorem s63_ok : Priced s63 0x10000000000000000001e7b0000000000000000002 :=
 join s62_ok s62_ok fee_s4_4 rfl rfl (by decide) (by decide) (by decide)
def s64 : Shp := .join 4 1080 s63 s63
theorem s64_ok : Priced s64 0x30000000000000000009c060000000000000000004 :=
 join s63_ok s63_ok fee_s4_3 rfl rfl (by decide) (by decide) (by decide)
def s65 : Shp := .join 9 1902 s64 s64
theorem s65_ok : Priced s65 0x7000000000000000013044c0000000000000000008 :=
 join s64_ok s64_ok fee_s4_2 rfl rfl (by decide) (by decide) (by decide)
def s66 : Shp := .join 9 6384 s65 s65
theorem s66_ok : Priced s66 0xf00000000000000005d3bdc0000000000000000010 :=
 join s65_ok s65_ok fee_s4_1 rfl rfl (by decide) (by decide) (by decide)
def s67 : Shp := .join 6 629103 s66 s66
theorem s67_ok : Priced s67 0x2600000000000000032858b80000000000000000020 :=
 join s66_ok s66_ok fee_s4_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_6 : shape (Frozen.ownerShape 6)=s67:=by rfl
theorem price_6 : Priced (shape (Frozen.ownerShape 6)) 0x2600000000000000032858b80000000000000000020:=by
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
theorem excess_0 : excess (shape (Frozen.htShape 0))=0x139090b400000000000000000eef3bea9463ed00:=by
 rw [exact_0]
 decide +kernel
theorem joint_0 (A : Scan (project 120) residue) :
  pr (fun o : Shp.Orc Node Answer (shape (Frozen.htShape 0)) => ¬ Ready A (shape (Frozen.htShape 0)) o) ≤ 1/2^33 :=
 ready_dyadic A price_0 excess_0 (by norm_num)
theorem excess_1 : excess (shape (Frozen.htShape 1))=0x127c75e000000000000000000cf72df4057da800:=by
 rw [exact_1]
 decide +kernel
theorem joint_1 (A : Scan (project 120) residue) :
  pr (fun o : Shp.Orc Node Answer (shape (Frozen.htShape 1)) => ¬ Ready A (shape (Frozen.htShape 1)) o) ≤ 1/2^38 :=
 ready_dyadic A price_1 excess_1 (by norm_num)
theorem excess_2 : excess (shape (Frozen.htShape 2))=0xe6f4008000000000000000007e924066e74e200:=by
 rw [exact_2]
 decide +kernel
theorem joint_2 (A : Scan (project 120) residue) :
  pr (fun o : Shp.Orc Node Answer (shape (Frozen.htShape 2)) => ¬ Ready A (shape (Frozen.htShape 2)) o) ≤ 1/2^44 :=
 ready_dyadic A price_2 excess_2 (by norm_num)
theorem excess_4 : excess (shape (Frozen.ownerShape 4))=0xc8e6a40000000000000000006036e9122582800:=by
 rw [exact_4]
 decide +kernel
theorem joint_4 (A : Scan (project 120) residue) :
  pr (fun o : Shp.Orc Node Answer (shape (Frozen.ownerShape 4)) => ¬ Ready A (shape (Frozen.ownerShape 4)) o) ≤ 1/2^32 :=
 ready_dyadic A price_4 excess_4 (by norm_num)
theorem excess_5 : excess (shape (Frozen.ownerShape 5))=0xc9ad460000000000000000006036fac1a243000:=by
 rw [exact_5]
 decide +kernel
theorem joint_5 (A : Scan (project 120) residue) :
  pr (fun o : Shp.Orc Node Answer (shape (Frozen.ownerShape 5)) => ¬ Ready A (shape (Frozen.ownerShape 5)) o) ≤ 1/2^31 :=
 ready_dyadic A price_5 excess_5 (by norm_num)
theorem excess_6 : excess (shape (Frozen.ownerShape 6))=0xca162e0000000000000000006036fcb686f5000:=by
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
def v43:List ℕ:=dS4 0x10000635e22052b96 46 70368744177663 632 0xc6c5fbf0d99c0000000000000000000000000000000000000000000000000000000000000000000031b175574447000000000000000000000000000000000000000000000000000000000000000000000c6c5aec9500c0000000000000000000000000000000000000000000000000000000000000000000031b1620d65a10000000000000000000000000000000000000000000000000000000000000000000000000000000031b15868791c0000000000000000000000000000000000000000000000000000000000000000000000000000000031b14ec38e78000000000000000000000000000000000000000000000000000000000000000000000c6c5147a96cc0000000000000000000000000000000000000000000000000000000000000000000031b13b79becc0000000000000000000000000000000000000000000000000000000000000000000000000000000031b131d4d9c40000000000000000000000000000000000000000000000000000000000000000000000000000000031b1282ff69d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c47a2c5550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b114e635ea00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c42d05617c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b1019c7cb400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c3dfde8b9c00000000000000000000000000000000000000000000000000000000000000000000000000000000c6c3b94b2be800000000000000000000000000000000000000000000000000000000000000000000000000000000c6c392b7d3b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c36c2482f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c3459139b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c31efdf7f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b0be1aaf6b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c2d1d78ae000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b0aad117e60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c284b13bc40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c25e1e1f700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c2378b0a9c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c210f7fd3c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b07a993dd9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c1c3d1f8fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c19d3f021c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c176ac12b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b054064ab00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c129864a540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c102f371600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c0dc609fec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b02d73757b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c08f3b137000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c068a8587000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c04215a4ec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b006e0be39000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bff4f05454000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bfce5db748000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bfa7cb21b400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031afe04e24e70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bf5aa60d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bf34138de80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bf0d811640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031afb9bba98700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bec05c3d7400000000000000000000000000000000000000000000000000000000000000000000000000000000c6be99c9dc4c00000000000000000000000000000000000000000000000000000000000000000000000000000000c6be733782980000000000000000000000000000000000000000000000000000000000000000000031af93294c1a000000000000000000000000000000000000000000000000000000000000000000000c6be2612e5ac000000000000000000000000000000000000000000000000000000000c6bdff80a274000000000000000000000000000000000000000000000000000000000c6bdd8ee66b000000000000000000000000000000000000000000000031af6c970c9d0000000000000000000000000000000000000000000000c6bd8bca05a80000000000000000000000000000000000c6bd6537e0640000000000000000000000000000000000c6bd3ea5c294000000000000000000000031af4604eb1000000000000000000000000c6bcf1819d7000000000000c6bccaef961800000000000c6bca45d963f1af1f72e777
theorem c43 : lev 0x1000031af0c2a2293 0 33 t0 t0 v43=true:=by rw [← ShrincsGolfCandidate.Match.Cost.Folded.same]; decide +kernel
def v44:List ℕ:=dS4 0x1000edace056084bb 51 2251799813685247 755 0x3c4ba659042447b363bc0e4c68f81cd8ab006e1ef3e1bd4afa83ce9185e43ef87a70cbca48c58f399589099bd1e5850f295b7a3c99f7afca0d07aee3304721b0f3c0fed946e61e7cd6ecbe7a4378b7fcae4f906ff0903565738e3d31ddc8c491c6684aa40bba387d57f3f110c7047ef0147e08df4dc8cf9eae1bcf00f8225b83778eb3dc7a746f855bf30a740de2d1fb9f7ee1be8a93e7bb723790cf02d85a46f01c52bc8280e05ae63cdf831cd614b2deef83a923cd11a9147585bde264d70ea47b3e782421cc38be2cfe6a3a005831319b0735d68b9be4e8e61888f86af91cae2f794fb103a4c3c007275c6544eab956e20c98700a46e1019213c384cbae3190e1ca1015c6650c42ea8950d1a891d18af11a8f970160a02354d4e07d3e246a5053ad7f780d386899470951a4c2fcbd2438345a3a78d01fc66d6a220e5df0d09f021662821a1926a226ae034eb41523579868f5c2d6011c0d13081163b311aa6b18d006ca36734b34a16686dfdfedd13fd0d8d0affc01941b76a49101d0c369cc790c0b386c98fe8ba6298d8304895f2991aeead6a4cf6835becefa9ca9c5d3fdd1c9a958ba9e9388a21b16c5ceb60dcdc2e6e761fb4ed05e95f0c795680c0d6ea8d23e0185c4a0966d2630d1254bb0db8616048747da18c1e80417376a181b752dccc682ffb8cb7b7be45dfa87ceb0538bf50bbf4c71b17db76f6d0296301071b2a89c860c1349876a18c0185ce1bd1517e9daad0dcce2fbb722eb8a805f86feb9c3ad0bf368673d43918f5d63470176328a8cba785c8656bfa5668608ca6b6f1fe2641930887046a28321ecb308a26863c9f79000480c6e10ca7108f185cf637a047a31a7ce6da7cec648a5f52e6e40c8d904f6323314eb60a762ff02a99fcde702f8568365da52260ae8a4d18b5c615e16dfdc5b6c2a9b0d8b1064457402d4d3b070adbec54baf44159b64f40c70a2b06069e1045c55d6123d2a240ab3836ef6998155c062544e722af812a72f8dc56d7c52c24bd0a89b4b4a33d01597f026e21ae2be824262e100596d918033ce0b4b14e20079a16a84a53c31a22d45b1c3729ac5a216f5ce0e88b38c61180fe015bf945a45cc82cafe02b03348590c913494760b1a777f1d9b4162c0a79999a02cc332bf6fce459ecafcdf8cf8b2a5949a6508166c3880408082c92b806c8c045d71a5b953058bc32cd5df76a178901f1a701e2eeda744722385d5dafb3d7cc0b9f13b7f5f4a128435b046de624ed6fd87d794474500c204bf093c731e614d41272c9442645e24f8126e260344b06ee12bdbf8951df389a959128d2eea3be262544e74c7d2204be57813629e89a0f448a2cd6136f568a4a42625b27c95627bc4e5ffaa9cc8409c3f2d941e1013735cc233ce226bd1ea5910744d2ce2d94108899d8413ebcfe132e47ab608202649c2b3170444c79f71c2ff2893e469357b9313809a92f6c2c26e0f84c087d44d52796adc6789ae2ff1199d713b63eb2fb042280eaaf344fec50e7f9e091430a27797b3949713a3e416da23028afc6d6060dc510089a776470a1447afcf7d71413bab712e30280565a6cfe844fd6a3b3ceb289f62a792a81413e70345bf47c26720f3280fc8517c5c27626a8a1b81b3047da1421a92c8b3ac28c5735c2e4e4530c8388de948a83dcc118b4d15286bfc1711a2a5804e4d42203c5e272e695607f315682b19c0fd51e1d45a741f8ba9f37abe83eea8747920307d5e46010f300fa6edfdea5bc1f38612f610ec3e6254a982f587c9f623d08ba0f91248abf5481dd795b10b0203fc25a30acfe080118b33bc0810310db933a2c20c3b7348410041edab5cc39b884761ad49785108d9547c39bc2115239015c4441ed6b997cc888382db73c1160f9480e5315d020dc1919c6c34416bf5b1efb90829150cddb0e1043bd0436c342081ba00946e040dc7e7698dd881ba315f445c104b19e5e3ca021052aa32bb4c3eac4cd84bdb0870ca4ff70411111806318794225b4a48a20e4450496027896089f88a18e09c11386826778142254d547fa75844619325601b88862abddcbf2101d0cce4ad66221d3eab2f5784403e8166370087991c56827e10eea0d01e0d221cf5aa8bac1c43883ff13e2488974e4b4ef9a1130f73afeb4820bdd76cbd4e0471eb641be8808f57304d282411fbe1401a372240547d3b604447e37a19c38d88f40d1a62c0811d80d51593aa238f98bdffd5842c3d9987c8f08e79c04eb41511c1fbb0be60023693ef1ed25846a9f3cd736288d1a37a56a4211b2278ea4e1e17f744e6c7dd42fd0e0c7b9970603d23fdde5d0b011ab2ee4ae18c1c9b89847431d388f64c0586418d09367410c89ef8f1dd9e1916e9d293b183222fe1974ce064180ef34afa0c7b5077c30ec18e558ec0e0c431a9c7a4df2a0631b9bd02b970c5b890008d721689fe15030d031ae985e2e5d06316beb5021f0c5b9002e27a218ab55c5f36a8314405586a5a0626bd7936a580c4af9f0ab3281893410dd4b1c31f43756fee60640e517216080c8b88194fb6816fb060d263e833bb6d04fc5886825cae6b03a0d1410cde878c1a3921c5e55e8347bb9d719d9068e370651f290d167f514d0d01a1cf20f6c8103415da78abf0067e26ffaebcc0cf393fa24f8a17af42f48153834112e3bd318067d2076781690cf1fd3c0d42419d6b72c291543398d3cf1a28067131556dcd50cdfbffbe6d3619bc5b6d66bb8343cb02e342d86ad8e488fb090c41e8d9b926c1b655d216e50036f9040c2e6e06e1a243a60520dc246e2357701b7928069f32836cecfacfb8186d48a5b2e8880d9ddfc9e3d0a1b25dd5c508c03127c006f17286d42bf9160050d9badf380c281b2159b89bd20361f2a33303186c06ca72be590d7b9ca2b7ff01aefbd90781b835d5c398e8db06c6126b7bbe90c8578ab8a31c1c7c54f443080394b9509647c0730058e2b3b10e65d72a481b01cc98716549f039793cf0f65c072a2539979a70e492bdb285981c7e2f7a885a033a5be4c25e68729f3c7cf61f0e43b65098f601c6c6e262c56438b2b67b6aa9071310ac194050e1f7d825221c1c3553a6e7d48385d6c8c9c28864ffc9d9b2370eb203e3bdc081dbe3a1a5838c3bd9ddad1c8907837cf86b2740f12f63bad3b81e266140f78e83c3249ce51d90780d4803d11f0d977b8ef7bd00f23acf0e56001e30b653a24c03c36e0f438580781da9cf953e0efa6bd1793481de62d7aec9483bbd83adfb6c077419828bd340ee1be6db9e281db7e8befc3203b5ad7383acd0769081990da80ecfd57e8b5b41da058aa528f03b348ba6ea070765484ccdd000bca9ee1167c41e023122da5183be995f4d388077cf800d720a0f09b96f5bacc1e9f53923d5283df0c7e4aca807c5d23ec868c0f9a4949deb541f58f63e1d1d83ee3fb19e70207e0c4c422d400fc76c1ba20601f952f52a26103f2d3b813ca907e868547fac20ce736d96872c200799661c7983fe18ed3efea07f65daea29480fe4ccd251f781fb98d486f6403f46ebc95a1e07e383cd3ef060fbcd9206af2c1f6ac64bb15483ec75f1ceb0b07d4d7a8cd6120fa21c1c560b81f365a4d11b083e5c26d4cf4507cb8acd901760f92296e3c3dc18db47bef97203f29cb5e4b9d07e25a1d11dae0fc0a60db41401f7514952ef103f14f134145407f0ea8df3b8c1006bd94030e82066f8ffa43e841f9f2a0a7be084e7b794070010a461fe23da821572345c341042abd09c46870853ff8b0031c0de8f3c07fb4821bf17614be4843476d6d72ed0861d66588f6610b552941372c215fc1fb904d8428bde23e53f084adc0427d841088eada931e8210b21ee874e041eea9cef6b10838a0b16975010678ea9b336c20d10487e13b034da4eff20260850205f3045210940947ad05c21212995384484217841f8833083e1bc71e85a107892e1d3b5c20efad9cd9a18420bbb4506fd085147e280b5c10ccf29a4dfe822020c4d7638045446148559408b744d8fb0a80eac0e9ac611823752342c625846c73136af7e08d915d79dc5811a720dbf6bb423339455b2cc0464a4c8106b608c4803649990117a2b30242e422dea3624bf3045a54cfc603908adc4faca856114ffa52c63cc1c8f233b58c5046296e9f2af108bc01e3ab9fe1173e9496791c22c9f5d6f0418455d55e03e2108abf69dbb658114d925150ce8228772cd4d6284520efe5314b08a070648846011415d11e56dc22d3e5276b7b8372df9b0042509097e218cd8a12711497cd1f0252e7c726d0104a6472a31f3f094e55ff9134a12946b50124dc2524faa0190284a2e8e06c0c1093e8692194fe127ac7df9b25824d83dcc102e03d62857a37060952fe0e93222128d1d6b64a3024fec90916b3049bfc89c4374092e6a0afd9dc1259a3eb3eb3c249210a4ed180490884b2e0c7091e0c181ad461230133736e702468ac46b08383a66e77c0e1109437613d5e5a128fbb9ac9c482560206800bf84b72592b9119097c087bb3fde132ab9a13d00c26fde12df7f284e66e9b9d6ef09cbab633d856138ce1c3c3e4420419026436a84f4fe908008f09e354f9a701213aa178fa9abc2735ad2722db84e13c7435f7609ba86c49c58c136602674cb6826acb5e4ffee04d36f6a2712a099f721c874c00ff229ed4a4002710fe4aa0e784dfd73a7afda09b48cc2086ee136701e7556c426a97106bc0f84dade35c72e909c76321c4ae613c86725bf9a427d32f74f9b184356af8ce7350a712cfd06b3614f551f94bd3c29bfd423b54585367f41ac8450a617ed916b4c14b90eff2fa002945fcefb1048525a7eabdf330a42215e883c81476b639ef07c228da124d008852d64806d43e0a521f768a2bc148b02ea99b982908b6b8371f051bf93aab60a0a361ac7ff93a14608425dc7e828c47d5bc14f8438ea45177890a965b2f8a8c4155a6bcc2005c2ae7e2e391e18564799a01c250aefe37da08fe160ec83e497302c0c18f71014057b9467543060959da2d35494162e7e0072f782c12ae5fe5f0857da837512a30aec4f454c41415c199d5cd9b02b69477d0e0a8567f9b399da30aca75cf04c5c11fa0a095d6942be2bd37c9f50577d0c7ffbb50ae9ede06633e15edab2bc035c2c527b9511e30597e8c28cdcf0b4472f83fd1613a8a305263d42ef35e674d0005e4a230584280bbb85f951b2c17644eb43f6242e902f49a78c85cb2c03fe0240b8d25d49184213ecf2606e72c2eb3a7598ebf85ce225093e890b9305e58abc81710535f68dd02dfb71e9e99c85bbc10a5e62b0b7aeb047edce13648da0b10c02fdbfea38bc4060591c765fcb0c1db0be2c04218581c85586c030f2654d49518634fe477f5990c6556824135015abf67bcb66032015c58f12f0635bf0b86e910c596d164a3621893f50148ba830f48f501c60061a08db48df90ac649bbc88b018b20a8c559903133cdf5f9b086292ade5e4760c73dce66e9b8192c6960a223832cf22c239b005bce8e3f00950d0c77f12c9b21a77930c9d888350cf0496b570698c1eb5abda0d20fc9e9c408172bc25a1b33434f2c63a3c4706944221817ee0d1843f6fa1a01a171cc6ce6803408123541fe05ba2631b79280d56fae0273541af12022007cc365c1c95677a86d7b5bf176bd0dc08090898fe18fd2c498be7c389039cd61db8719db67a4c410e1a18c14ee6a1c07e212ea22437c56f1caffa86505ccf2f2c60e087df3c7a761befa4f2498b837b1ca12c8fe86fa39e6e63f60e2217e28669219b609f8c5b7c3abd597dcb83876021ee64cb40eca428ff9a981dd22751ef1d43821d1daecb20790dc4c327890f0611860d79e1de0d508920543b869e0c782786e850b12b8df0ef6f77c3be2e1e1d7c04b1bd03d124184417306f445ec75f180fd473ddde8061fc310f8f01bc3f8e6091201787f7958e266af0f01c5e8af958207239861e7ac405c488448d28801a032eda4d0fef4850a91801dc1167ed9874412cf5ed5cd8883fe3c26ffb310af7b2c902801f3586738574c44692c127829088ab5666dc68115452189ebda20c1c5bc00df445549c01bd0e889c4c2dde8b11129f9c56384020f94e88d7f384716cc9cea1308fd1102c4253121abedfd0464221f5e3413bbc49b273ed60430940fe40e10d212a15e7c76538237bdf544b82c4a572eddcd218954393c60231124e12db7456a26bb1b20f37c44e1eb104845f095b0283ce39d13dc17d2fc8b827fcfbc61792c5066fe13970489b7e612d7c91143c1d7f819ec292b3ac358d94514feb0901e70a974a12e9ebe1543fafd94064293871959e36456513938846a0aa694de41e8815e63295ab6382c929790b0eb058ef66b7e8f20b7d3b60627eb17188c1c159562d848dab93dc45de5fadd62830bb137ba43ed6184d25c3241583098637bd3ba464422adcc4748c96dd6aa3ec018ed30dba8ea4331fa55f5c7cc67fc0c618dcc8d75827d492471b0e99e1b3c10371d2eea80f306ddebb42eba20e1c4ac005af51d19b75f8db6e3bc79a06d2784780a0630c3a50f1a0221169e81ef263996cd40407d1fb358aa0849a9510afe590a9c93dc565421f4a37b3a31c47367fac04fcc92f767455a20929635d9ee9ed262bd8554ed36506244f61d160a5f0c2f59277956957f96afd52cef0798cd7365ddab890e05f0c5452564374599f1a3758255037bf99ec2410276359b45334a103310dfb3c7423697c1db00eb502abcf6dc38abba8f3ced3215d8f483d607ed66bc9f4df9611
theorem c44 : lev 0x1000031af0c2a2293 9 1080 (full 200 v43) (full 200 v43) v44=true:=by rw [← ShrincsGolfCandidate.Match.Cost.Folded.same]; decide +kernel
def v45:List ℕ:=dS4 0x1007dbece5c6a7b65 54 0x3fffffffffffff 1005 0x2c124a9cee9ab0a8bfa1dedc1b02c301ae683a1b0acf6c8bd696e42c97af89736350ae6f99c310cfc2b000cf1bb6eb0ab3ac2b5cd8242b387595bc6b50ac78aa92d58102b609e5b549ca0ad576f8040ed82a2795aec2dea0a85839271807c2a5484bfede4a0a93bd45a3f3902a5e21ebcaec90aa7027bb29c482a570556eae080a54f36c08c46c28f2bcfa38a430a60ec47b6ddc829367094dae2d0a6910eb296ce02974d22b86a310a735dc8bf6580283da0f4533f00a1d812af7b00c285fca7f2ef4e0a28e2d2b84ecc28ad6246f7b270a3858d4c6ccc0290d6154bad510a540e85825bd827f9e46ddb6bc0a0de527aaf2702856e9c64da040a21dd1cf952a4289e533954a860a35bd67b2c5f028bb3a7b710180a3ccdc6338ce02751b3e5f827d09e3daa1944594277d647e74b2b09eae249a438d02796f61c151b809f58bc69dce9427cd9b937757509ff5bc709b40c26752f98ec56b09cf54f73cf40826f06e80f0c9e09d1f15b15dce026b44a3b232b709dd5524d85c30269f8307bd23f09f32131cfe82824c5f687f2729099a46a739589c2535066631ad809a5f3aa51cec425d6cb487bcc409a98e85f23f80268dd0dc2ef9c09ad028afe66a42740db2623f2b093af22a09a614260caf46e68b8093970ac58c4802663450b52e83093872cf0201f42695b1bd0115b0948f8108068d4268a1493f150a09582a6e619d8024bd9fb90264008facb76e4278824d48b72375ff090d60a12701a024e3475fe91800925ee00176a6425078aee12bfa093acec153ac90250459fc1c2f208df3e765c8aec23791a021aa9908f1478295293c23ba1a8ef4792090907d6bfce48241debeab2a46091e9aa28b8d882446407576ffd0930cf21c117b424734e7b4a88f08cd766590b14c22e54d9a2876b08c940a99a5f642322cd8474a4c08d14c86cc53642358824eae0df08d3d33a70029023870c9d3c86408d83c4493352823b63c4b83460090bdb48931f4421fb66aabcab3089cd4f4ced2ec2216b332a808f089306c9f531a8223ccff0390f108a2d3885f3c10223302621e97b08ae315caa2b8422633ed6f73b008c2d3ad4571282303212a6e461085242450dd70421835258b1e56085b4cb16954f421d5dd0ffbc9d08636e2bc3cfcc220ac69161d3e086619f5de1bec222ddd0bc259e0873c0855308f022497f78d5117087cac2ca689d82241702acc211080b8829b5872820429ac6ced230813020d1c4f3c205aef94f5bab0829805c7e76682072db05eb86e08398bf48bc5dc209dc57b17f080845ddcb22ac5820bc9ae32f5ff084f0d3cca909020c49f47d63bb07d4b9076d486c1ef69afabafa007dc2ff0418abc1f173bdff116507e4a0099c47741f515e0218abf07f8c43dce874c1fac5290927a008084f7e68dc84200454aa0a7e30822dc306c352c2044a5a1df49208348a9fbbbd8c20820b82a182807b51214d11cbc1e78e9c15d0dd07b6c258d7ed9c1e9b0c16154bd07c59c0175d5c01eb3b07596e2507cb9d20e502f81ec57cb0a546107ce09dc5125401ed7ac593b61a07d6559c2b8dc01ee60a8c89dea07e50df6650d481f3f8abac33c10768e773c1c9f81db52768b6b8f076faaf1ddff641defecca0a8d1077023ef82a52c1e215a66960d60770d50f44bb841e60a5ff6228e079f10a24168781e317a1ac93c407b11fe41fd5641e1e5a202cf7c07bd59f26aa7101e80065800a2f07ac6eda141c801c98b7a22ff46071b3e0361cd101ccea9c01aa0807190ca58259841cffdf9fb9cfe071a6af3bbeb7c1d2aa14e07373071e6545a914bc1d1c79473b9c9072c7dcfe9c8201d47525637baf0743b23e7f63841d35277dedaee0758ddffbb540c1d189c8a37c84076924662188441d1d6e05fa19206d48aea5c38dc1adf55109ab5806f0ae1c3a62f81b1b57216e62506ffc69f25d5c41b59a44b2a7b0070f3cb4f0d94c1b9c028eaad59071a953b0b21181bac0b108d070072466e935de101c1b9cccb12ba07274c74553e9c1c5003bf825380720fccfb6c3c41c7eabe81c3d5071fe5340213cc1cbe55a1ac72f067216d648ec3c1a40d7e6af5ae06891a65e1d3e01a44b4bf7933f0692305f0385581a531435e793b069fe8bd4946501a6b445bb54c606ad01df66a7681a57f724ad62f06b9a07e246e7c1aa1e9348c8f206c36306ba5bd01abc3df52821a06cc6c4cc8d9281ae52fe6b2b1d06dc77ad10fb3c1af2171b9cd3e06f0417e3f4fb41b7faacf6f67f064e978fb02c4418c6c396223d206623da7049df018da3876995ad066e0d346723d4190ae3c813bf0066fe58a02bb44196958cfda7f0067b4a7d57612819f4baadbec630671574cdb2a141a0a918629a370664ebeb5a65c41a10a5b08cfb90665c638053a5419dfc625c216a0685590ab6cebc19f763195398d06915c960ff49019fdc459b07b506967b82b4cb341a4b4c5c769560692bbdee882f417a0ca99549bd05c97f2cecf46017d65b940e4d405e25ba48ffb481809102b95dad05f1297b478754182cb30c97fbf06000be2bc77c01839a69e58997060fb46f1e02bc17ff0993ddecd062463715873e41866dbcdcc2af0632f731b76fe8187c9cf49d112063d68138e9d5818a6723a3798f063ea50829484018dff5a9a0edc062c1fd623bebc1927582ce708e063dc36aae7db8194f7f103f4e5063d9ee80591e0196cccec0d7b9057b7434f07e4c1644ac2782fa7057deb7fda525416184287c90dd0588644588695c16891b2780133059097a610b3d016a6c677b7179059829dafe759016c189e9e676f05a0506ea45eb416dcfc273806205967a8ff05c64171b5ebbbb98005bb77e680e4e417481aa77794a05c9b3cd0932dc176e4efc540f005d5aa989cf208177ce728c4d8805e0369919573c174251b3b2a1905f0f404d838f017bfb8a04f6a805fd1926bd9f3417d33875d3eeb06072dd962bbf417e23f5cd1e510531bd616745c0148eca5ae630c0518f5b7e995bc14c9bec67992b053009f4899e6014f5d79cac762052f329a35d59015186e9298fe8052eb6ce3ed5ac15287f8b91b4805325c73c7c238153166e63637d0524ea9b10b00c155385f6b7e33054a725aceecec155d3f6e43d720555a3f5bb728c1567f26bb01330561ebf967492c15748728c2313056fdf3d8a670015387d5f2635105837a58d7237c15cb8872d5bed05907488a1ac5815f08e603ae6205a1c43d98f50c165d73e78dada05b0ed2dea760c167ebca570b17059ce64f47645c16ab7fbd688e705bb77924489ec16c95bf3c002804c63817a3a5c4132689280cb1104bb3237f265781355b557c7f0804ca7ec5cffdcc12ca8865db57604d294a60ff448133bb3951757f04d8ec205fd4bc133118165f34504defda0ba8278133edb9aea6dc04ddc2d484e30413552bc2f604404dcd4e5225bf4130e378e5ce9b04e269303548dc13c5b506cc91404e788ec9d2f5813f038f3219e204f31ce6861dc0140b06822700f0504310a7faf6414151f2f8586504f1487daa25c8143a5f3fa3c080522d180e474301467535d94e7f0525a8ef00ac6c14a2cebb75b560523d049afbd1814cac773b199e0524a0b766e758144a3e593a3e605357ae6d3f4d014dabd08e1ddd0541b18fedc42c14da37f801ecb05487b326bfc7815042a013d147043a9aa34ab36410d9e2d5eab06041ca6f7cb529c10ef933f5522a0448beabc2dec410f4b49cc3cf6044d25a70474cc11025b789f496045223c16dedac1111462c341780455808d99f4a4111a2080dae16045a02c10a915c10978b0fe4eac0466b7394f3ed0116242f0c0d3d046e91c23d2b7c1183e0afa20fd0476dac384fcd811a6716548c3e047ef9b15dcd4c11c71fc6f204b0486e0e678c12c115887d9fc7c8049158efaab20c120a6dcce195204977cab4f588c1220b1135a84d049d67624cec0c1233e32472ccc04a02823ce7c50123acf89b3379047b51e3f74478126151797669f04ab394fe22dac12714e000939204aebf4fdcaa3012854c1d13e2e04b29392d4911c129a6ea6f2a3204b670feb037ec1208031b97d1604bfc47ba57e8c12e82c001662704bf13f4a5e3c813060dffdd69604c2b853335edc1326e5edf12af04c3de426885b01346061e69e38036a5ed386c5740e8c800c428a403ab4d8d85269c0e836456dad7503b4c4089204c00ea8b72cc3a8703b233d4e54fbc0ee33e2585fe103b04a9b5de4f80f0dcd3d3d9f603b7e3255f17900e585f1c05adb03ca117511fbc80f0c0182c658903d1f52f8572600f13ac8a9c1a603d2ab345466ec0f3efced5c91703cb82c133f57c0f6650ced90d503c8d461b789900f6f55742ddf6039cf54e2a8e2c0f73c66803f7803e1b944b6dc080f61486fe50e403e95df31c24c00f6d3bb1fc8f103e967348628e00f9133606f51003e3ffbe7ae6800fbdc148eb7de03b0d7553b4f680ff6ca34edaaa03f8a730a3452c10091e8d1feeb04041d9b8039ec100b5862335a0040ed6290e46681009416df00bc041158d16c1d5810167243a04b603d9d6051d8d70105ae0d05c89504166f5c101d44107e31c13dfee04187bac1f6b4010a0088f6996e041cd44db2e4c410bd67035fdd2042dae51114b3c0fd802fafac03043e7b5113809810e80b3e43c32043bad261bd8981100176249120043d21348b582810febcd5cda3604455a83598d7411078cc63d96903fe34046d108c1147e5f89c9b9044facf80d15ac113be13ac00660454b106572b481152cd07766670453e3f117079c0ba2a6383281302e384ab4afc500ba97e64e734102a77df10f84ac0bca3e39f25cb02ed8c809b691c0bcbcc4c8112502f0189f37428c0bcb124eef89702f320a1f2dd200bca5429d3eb302f559f93a61440bcc348b1278a02f8cbd0fbdd4c0bd125e338b7b02fb55388892780ac953853907b0305cbfad0eee80c032c349f8fb030833f27e06500c0fc7c31a0d2030bb3ba1e6b880c1fc5bc9969e030fc84710c7340c319505d7b2903142dfc69ea800c4676d8bcd670317bc2e509dc40b55a3c425b0803229e1cd09cd40c867cd73ecca032450c2f250100c9229de0b2c4032645cfee6c840c9e0ce530b140327a212e29e900ca47ec4a623103297cd24517480caeac672daeb032ac3ffee6b740bab845f1731a03344eb9643a280cdb28c84e167033524ddc2f54c0ce127bb450a203371527fbadd00ce9c287e83880339a7d56efcec0cf36a37c9156033c90213234b00cfd440e89ddf02fdfeef27aac00d260946d4e9f0349965a7c91040d2795187b92f034b5fd21bc15c0d2c57306989b034e4b1f5fc2d00d358161da7be0350df172e3acc0d368d4962e870302ce5d8d1c200d6d79e15e9240362a126ef72480d78ba5cdaa2c03667bf5e472dc0d8a750139e43036b8f87873bf80d9f9333d69310370ffb2992b940db58c035e28d03217ca87fd5240df846d0deef5038468aa38f3140e06a559fca0d0384fd13627db00e17aa98c607103861831daeb200e28597f95bf70385caa91a20780e2e3500bf44503359d7cc0de3c0e64c7e552e130392d8b4c291480e68d44fcb48403956972caee0c0e70ec3bf5d9e039acd51e687b00e72543f1c85c03a056ef2e03e00d14abd70619c03b22afce078e40eacb70a56e7503b1cf88a498540eae4cb222b8f03b2e3b28b4de00ec045a95c81a03b050fd13e0340ec99615b3c240353dde5c6d8c40789e839b026701e38aa8bae234077e77105e65c01e0f332761d8c0796755d62e8a01e39769ca33b8078605c0d104201e66dff39017807a10b83e813d01e4bca6151b68079963207dcb901eb579fe58d9407a6252c7f6d501e7b5823423b407b340913edce01ee71d55f34e80656d1439ace501f3640ed821a407df0125a2b0601f5126d99e80407cc67e97cd4701f7c8ae8841f407e0b5836bce001f42799d8059807da3829325ef01fb555c8df9a007de7da8cd4e601f6b814ce9f6807ecd66eafccf01fa068e98d9f407d6e67e3e36f01fa159e41517c068109f3eed4001fefe3978e7c807fd5f69b214e0203e60cbf6ad40804a14bcdeae01fed934a35c88080f65a1179920204049ba3ca3407fe3d7267a1e0203048c8d6854081d9dcb9466c0202e3370fefa8080ca0d7b0eca02085607fb19880818b4e7f85f40203ffbabc4d2c08256993b879f01aeec5eb3216c08326e082bd78021004911d12ac084d269338ba0020e22aad396dc0839f3567fe9f02133aea6e10100840d99679bbb020e3371f9e050084b47b90496702112bd257f6b808333d1c788cc02120d1c175c4c084c5464e6072020e32e410902406e389bf78b7d021c87cd7f5d1c085dd6f48bb29021803557cd9ac0875d13480e56021aef2c3f84780867d15c070f7021fe7638d9dd0087b548e109fa021cad5d248660088bb6b90118d0223afaedf19fc087e09a9c2aaa0226220d2ae67c06fb2654239ae022d7688f7fce408c010d4ef5bd0234db1fea0a0008be90029f4b40230ba6354da9408d9191cb6dc702325dbca64ad808c8544fa83fc0237804515b01808da28247c2440236f110b01ae008f2790e1ba87023beb19025f58075d9c4e0b63b0248edc28fcc90091cfb11fc394024572fcd29190092a13390562a0249be588f7278091b4a931ddab024c285652fff0092f22c0e6c3a0247fa9884bbc009362fd8773fe024d89474f81a409246b1681d8e01ebdffcee552809615ade08ae6025285e3c8b2bc095e9d7bdb01e02576708dbbf6809474338a4b0e02572e52ce2a04095c4408969e1025112c8487ed00958bdf12d0420255f33887a4240941f05ebf6d602562311d2daf80792309c06a2b025c425f33d6e0098113af531090261501961c96009841931a867502619e6428a09c0984cfe2d6dc202623dd9fe5b7c098c5f4786567026345f360a7440995dcd5e8104026628166f1fe008055d9b55aa602736dc2320ee009cbd47acb71d0273f8bdfd0be009d2aae7668a40274a3069f940c09d8ff30a610f0275c437c6d89009da4535aed7b02777498c26eec09ddf505f456e0279bdb53f69d0082765dfab6890286e4bb1312340a1a122afcfc4028554c56716b80a1b6317d23170286bef8355f9c0a22c0ef5f18e02891da6c1ab580a296ab1a1495028bb052d3f9600a3159cb0a8be0215e2be8898200a6d18ef1e0d7029c4b369a4b940a6ce54eb1822029c0c0f4b4b600a6f7bc9cea48029c3f293e1a3c0a7067cf3f355029bad981399280a70d87e9755d029bd38d1ffe8808cb81879273a02a83846037c340aa1f0864566402a62af15cf2240a9f04ecc139e02a72fa26b41380aa695970bb4e02a976990486340ab179ac3bd8f02aca05032a6b008dc82a85611502bdff65c2f6440aff3e229b3b902bf55ba0954400b065e7e1d41f02c1af5155e1940b0db91dd16c302c38fc069e5340b150140d658302c6307ec51db00b1f615bbd68e0258b99dffcb780b5eabdd6e15402d8955a1507440b60ddde4061e02d9214e125eec0b630a976fb5c02db3f3fb7a61c0b7131064073e02de0294adab8c09c7f40873b5302ed80478169a40bba943c937fa02edad3aa99a600bb7a6c853e8602eda36d465e640bb51eed4084c02eeed39e49a080bbb9d1ff4867027f239e4703e80bfe068a5770b02fe4a6dd975d40bfefc303cf0c02ff4908965f640bfb00b454b480300996ef695e40c05f11fe070f0303954e15bb380a3c81d972bdd03163164b6b7cc0c5c39ad486ad0317904eb2ff0c0c5e09187cd8803191b3fcdfcb80c6bd96525970031c619998f4280ab9d538cf25503304bb37de2a40cc1f2ccbdc18033160a407b2840cce25b0caca30333abde056a740cd5e146b505a0338928dd95a600b1a0fb021279034c6d17483cd00d2e278a606dd034c02b9e98d240d2f2d88dd86c034be2636d35b80d31cc0f8a41b034eb49ec7a9000b77d3189695a03614588a5a4d00d843320676bc03620a17b4d2640d8ceb2ae6f51036349a03fc8cc0d9419873d6f8036707df7ef5540be2147c4877c037a46e2b2fde40de4b1f12bc2a03791ecc609e9c0de860a2a9e5d037c07e485dfbc0dfcb9295f561031dc62baf6f0c0e53a0e97fd4f0396e9e0a437e40e6528c76b40b039af0042ec5e40e79e413f88b903a225ad9ef1a80cfa668572bc903b6af7acf95fc0edd76ce3a81903b8bd58a459fc0eeac49cabba403bd1986fd60180d3aa89aefd8003d37c2ca378380f4fd21a9f49603d522d307e4740f56e50515ce403d6e700d099f40dd1e6588ed5203ea5dff4188980fa96dc5a955f03eb605eeef12c0fb5987db464703f05992c4c7440e450f0159d160407e5b7a83644102a673c9f5bd040e5d3d4ea61810459ad0e4ca40414959e108a700ed30a3c863a1042d9eb454c74c10c1c52a2ef4b0434509854732c10e1b8aec3786043cfae40a91ec0f8e0269306c10455829f0a2acc115f0cd75f89f045912427ba82c1167417f45a77040b590192bdf811b8fd30f7434047064517b0f6011cf87bfcb48c0478f7071d90f410b65df4ec8c90490cedeb8cba4124f1c0c1439e049733a4a2b15810f7200053d5b04b20f7922340012e1bdf31745404bee5b8ff3ca01316c03cc53020471d579b4431c1399d01dfb96104ea1e53d20d6413bb5dc7bca8b04f06db42e3e88128749afb22a7050cd23b6bb1c0144346e45cc0c05172284d0fd10134dce7cd9a6a052fe6e8fa50a014c80a4fb61f105370ddf86074813e3bb21e298d0557f525bc8dfc1585ab5ddad1f056cb8fa2b7fc814c2ed41d5ed6058e90de980ff41661589e982d605a0eca4fa135c1597b780e7d8105c4244c60a76017335c538e39205d3b48b775930166905c2ac25d05f2dd323c03c017e41ffd2271b05ce1f54a25f04187582d1214970629394899a5b017fc6ddbf93ae0656b9d59c36a81997743a6e215067696309e4bd41967c1ebe50f806a10d0c2761ac1ac0e1f52f439069048db1b15e01b67898f1e35706e69f10fbb3ec1b241da2bec40071442e5f8c4a81bfccf1a0e9e2074aec9531f87c1d8b0c3c1b9d2075a9a4a7ef87c1e85e2170741f07bc3533d802681ed1602040d7007f25da04842c81fad63f5287ca0830f8e04fdfa0209fb8d3b2af90874b7d60a6f8c226d78666a33308a895914d3dc423da0bd807a8a0906e6e9c3c9f42533a43474b83095ff2844389ec26977b40b2c8b09c23f92a16bb8284df199382db0a3fb9561429042a5cd071703590ac9537530d8902c36e5552b5630b69fdf57c0c242e9c4232dac9c0c1245eaf6370c31ab3e2a161b70cd5d897d882843534f3554b9150dbb2912bf302c3908b980c23600edb966125de143e2389fc9a1b11038056fa3b6404423dba8c938811fb753528a0584c28a1d9dad651448ecc9e529f857205219a492517889f087b3d9466eb426e8c2d71c8e0317ede6f8812350031fa0e259b288742b8c0b7cf997dc0f553debb63a700d020507d6681faef
theorem c45 : lev 0x1000031af0c2a2293 9 1902 (full 200 v44) (full 200 v44) v45=true:=by rw [← ShrincsGolfCandidate.Match.Cost.Folded.same]; decide +kernel
end A156.Tilt
end
section
set_option Elab.async false
namespace A156.Tilt
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
open Shp
def J : ℕ → Jn
 | 0=>⟨6,8029,0x111300c0a1189d1eec3769f6516801358,245746031193624,245746031193649,0xfffffc81fb389e6e,0x100000000018644b7,0x11d80e8d78bceb368,0x15cf8249b20d56fd3⟩
 | 1=>⟨6,7748,0x15f3e2f3e5e1cdf6c69733c96982e31b8,331568912486087,331568912486112,0xfffffb49c279366e,0x10000000002c67513,0x11f657590f2683bf5,0x14ebf1c8da3b93d2f⟩
 | 2=>⟨5,6844,0x111300c0a1189d1eec3769f6516801358,245746031193624,245746031193649,0xfffff903f689a127,0x100000000030c896e,0x118d7ab51648f0f9d,0x15745a70236a06e64⟩
 | 4=>⟨6,6384,0x15f3e2f3e5e1cdf6c69733c96982e31b8,331568912486087,331568912486112,0xfffffb49c279366e,0x10000000002c67513,0x109fcdb585abae63a,0x135cf8c578306b192⟩
 | 5=>⟨6,6384,0x15f3e2f3e5e1cdf6c69733c96982e31b8,331568912486087,331568912486112,0xfffffb49c279366e,0x10000000002c67513,0x10b4747b6429e30a5,0x1375069216e537cf5⟩
 | _=>⟨6,6384,0x15f3e2f3e5e1cdf6c69733c96982e31b8,331568912486087,331568912486112,0xfffffb49c279366e,0x10000000002c67513,0x10c799e7416d39791,0x138b53878bed186a7⟩
end A156.Tilt
end


