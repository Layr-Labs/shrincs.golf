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
  v.toNat%2^120 + v.toNat/2^128 % 2^64 % 176 * 2^120:=by
 rw [project,BitVec.toNat_ofNat]
 apply Nat.mod_eq_of_lt
 have:=Nat.mod_lt v.toNat (show 0 < 2^120 by decide)
 have:=Nat.mod_lt (v.toNat/2^128%2^64) (show 0 < 176 by decide)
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
    refine card_le_card_of_injOn (fun v=>(v.toNat / 2 ^ 120 % 2 ^ 8,v.toNat / 2 ^ 128 % 2 ^ 64 / 176,v.toNat / 2 ^ 192)) (fun v _ => ?_) fun v hv w hw e => ?_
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
theorem fee_s0_0 : fee 4 4051 1011686 0x1000000000000000fa67e90000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 4051 1011685 2454427 4082 1314 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_0)) _).trans ?_
 norm_num
theorem fee_s0_1 : fee 8 1090 4051 0x10000000000000001221040000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 8 1090 4050 26740 3678 40 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_1)) _).trans ?_
 norm_num
theorem fee_s0_2 : fee 7 426 1090 0x100000000000000002c4e40000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 7 426 1089 23288 3407 38 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_2)) _).trans ?_
 norm_num
theorem fee_s0_3 : fee 6 205 426 0x100000000000000000a4290000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 6 205 425 24944 3190 39 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_3)) _).trans ?_
 norm_num
theorem fee_s0_4 : fee 5 113 205 0x10000000000000000031e10000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 5 113 204 30107 3070 41 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_4)) _).trans ?_
 norm_num
theorem fee_s0_5 : fee 4 69 113 0x10000000000000000012990000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 69 112 38981 3053 46 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_5)) _).trans ?_
 norm_num
theorem fee_s0_6 : fee 4 60 69 0x1000000000000000000e100000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 60 68 33480 2845 43 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_6)) _).trans ?_
 norm_num
theorem fee_s0_z60 : fee 0 8 60 0x400000000000000000001:=by
 unfold fee
 rw [no_bits 8 60 (by decide)]
 norm_num
theorem fee_s1_0 : fee 4 4254 1114583 0x400000000000011421840000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 4254 1114582 2657951 4082 1421 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_0)) _).trans ?_
 norm_num
theorem fee_s1_1 : fee 8 1120 4254 0x400000000000001324000000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 8 1120 4253 28046 3669 40 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_1)) _).trans ?_
 norm_num
theorem fee_s1_2 : fee 7 435 1120 0x4000000000000002e3290000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 7 435 1119 24292 3391 38 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_2)) _).trans ?_
 norm_num
theorem fee_s1_3 : fee 6 210 435 0x4000000000000000ac440000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 6 210 434 26060 3175 39 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_3)) _).trans ?_
 norm_num
theorem fee_s1_4 : fee 5 117 210 0x400000000000000035790000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 5 117 209 31642 3066 42 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_4)) _).trans ?_
 norm_num
theorem fee_s1_5 : fee 4 72 117 0x400000000000000014400000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 72 116 41004 3056 47 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_5)) _).trans ?_
 norm_num
theorem fee_s1_6 : fee 3 50 72 0x400000000000000009c40000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 3 50 71 57652 3175 56 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_6)) _).trans ?_
 norm_num
theorem fee_s1_7 : fee 3 46 50 0x400000000000000008440000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 3 46 49 52300 3044 53 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_7)) _).trans ?_
 norm_num
theorem fee_s1_z46 : fee 0 8 46 0x400000000000000000001:=by
 unfold fee
 rw [no_bits 8 46 (by decide)]
 norm_num
theorem fee_s1_z50 : fee 0 8 50 0x400000000000000000001:=by
 unfold fee
 rw [no_bits 8 50 (by decide)]
 norm_num
theorem fee_s2_0 : fee 4 4572 1287692 0x20000000000013ef5100000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 4572 1287691 2821328 4083 1506 51 (checker _ _ _ _ _ _ _ MatchCheck.s2_0)) _).trans ?_
 norm_num
theorem fee_s2_1 : fee 8 1162 4572 0x2000000000000149a640000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 8 1162 4571 29533 3670 41 51 (checker _ _ _ _ _ _ _ MatchCheck.s2_1)) _).trans ?_
 norm_num
theorem fee_s2_2 : fee 7 445 1162 0x20000000000000305890000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 7 445 1161 25236 3386 39 51 (checker _ _ _ _ _ _ _ MatchCheck.s2_2)) _).trans ?_
 norm_num
theorem fee_s2_3 : fee 6 215 445 0x200000000000000b4910000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 6 215 444 27053 3171 40 51 (checker _ _ _ _ _ _ _ MatchCheck.s2_3)) _).trans ?_
 norm_num
theorem fee_s2_4 : fee 5 120 215 0x20000000000000038400000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 5 120 214 32787 3063 43 51 (checker _ _ _ _ _ _ _ MatchCheck.s2_4)) _).trans ?_
 norm_num
theorem fee_s2_5 : fee 4 75 120 0x20000000000000015f90000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 75 119 42929 3070 48 51 (checker _ _ _ _ _ _ _ MatchCheck.s2_5)) _).trans ?_
 norm_num
theorem fee_s2_6 : fee 4 66 75 0x20000000000000011040000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 66 74 37283 2874 45 51 (checker _ _ _ _ _ _ _ MatchCheck.s2_6)) _).trans ?_
 norm_num
theorem fee_s2_z66 : fee 0 9 66 0x510000000000000000001:=by
 unfold fee
 rw [no_bits 9 66 (by decide)]
 norm_num
theorem fee_s3_0 : fee 16 2574 1 0x6518c40001000000000000000:=by
 unfold fee
 refine (add_le_add_left (Caps.ckRoot_sound 16 2574 0xf623dfc89656ff05 140 (by decide +kernel)) _).trans ?_
 norm_num
theorem fee_s3_1 : fee 6 492 2574 0x3b1900001000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 6 492 2573 70832 3605 63 140 (checker _ _ _ _ _ _ _ MatchCheck.s3_1)) _).trans ?_
 norm_num
theorem fee_s3_2 : fee 5 200 492 0x9c400001000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 5 200 491 59083 3320 57 140 (checker _ _ _ _ _ _ _ MatchCheck.s3_2)) _).trans ?_
 norm_num
theorem fee_s3_3 : fee 3 105 200 0x2b110001000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 3 105 199 119467 3558 88 140 (checker _ _ _ _ _ _ _ MatchCheck.s3_3)) _).trans ?_
 norm_num
theorem fee_s3_4 : fee 3 95 105 0x23410001000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 3 95 104 105033 3433 81 140 (checker _ _ _ _ _ _ _ MatchCheck.s3_4)) _).trans ?_
 norm_num
theorem fee_s3_5 : fee 3 94 95 0x22840001000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 3 94 94 103552 3416 80 140 (checker _ _ _ _ _ _ _ MatchCheck.s3_5)) _).trans ?_
 norm_num
theorem fee_s3_6 : fee 3 94 94 0x22840001000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 3 94 93 103552 3416 80 140 (checker _ _ _ _ _ _ _ MatchCheck.s3_6)) _).trans ?_
 norm_num
theorem fee_s3_z94 : fee 0 11 94 0x790000000000000000001:=by
 unfold fee
 rw [no_bits 11 94 (by decide)]
 norm_num
theorem fee_s4_0 : fee 5 5011 775120 0x800000000000000017f26690000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 5 5011 775119 1374267 4076 747 33 (checker _ _ _ _ _ _ _ MatchCheck.s4_0)) _).trans ?_
 norm_num
theorem fee_s4_1 : fee 8 1201 5011 0x100000000000000001602610000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 8 1201 5010 29086 3729 41 36 (checker _ _ _ _ _ _ _ MatchCheck.s4_1)) _).trans ?_
 norm_num
theorem fee_s4_2 : fee 8 622 1201 0x1000000000000000005e7440000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 8 622 1200 14910 3395 33 36 (checker _ _ _ _ _ _ _ MatchCheck.s4_2)) _).trans ?_
 norm_num
theorem fee_s4_3 : fee 3 92 622 0x100000000000000000021100000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 3 92 621 112343 3713 84 36 (checker _ _ _ _ _ _ _ MatchCheck.s4_3)) _).trans ?_
 norm_num
theorem fee_s4_4 : fee 3 48 92 0x100000000000000000009000000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 3 48 91 55691 3224 55 36 (checker _ _ _ _ _ _ _ MatchCheck.s4_4)) _).trans ?_
 norm_num
theorem fee_s4_z622 : fee 0 25 622 0x2710000000000000000001:=by
 unfold fee
 rw [no_bits 25 622 (by decide)]
 norm_num
theorem fee_s4_z92 : fee 0 25 92 0x2710000000000000000001:=by
 unfold fee
 rw [no_bits 25 92 (by decide)]
 norm_num
theorem fee_s4_z48 : fee 0 25 48 0x2710000000000000000001:=by
 unfold fee
 rw [no_bits 25 48 (by decide)]
 norm_num
def s0 : Shp := .tip 8
theorem s0_ok : Priced s0 0:=leaf 8
def s1 : Shp := .join 0 60 s0 s0
theorem s1_ok : Priced s1 0x400000000000000000001 :=
 join s0_ok s0_ok fee_s0_z60 rfl rfl (by decide) (by decide) (by decide)
def s2 : Shp := .join 4 69 s1 s1
theorem s2_ok : Priced s2 0x1000000000000000000e900000000000000000002 :=
 join s1_ok s1_ok fee_s0_6 rfl rfl (by decide) (by decide) (by decide)
def s3 : Shp := .join 4 113 s2 s2
theorem s3_ok : Priced s3 0x3000000000000000002fb90000000000000000004 :=
 join s2_ok s2_ok fee_s0_5 rfl rfl (by decide) (by decide) (by decide)
def s4 : Shp := .join 5 205 s3 s3
theorem s4_ok : Priced s4 0x70000000000000000091530000000000000000008 :=
 join s3_ok s3_ok fee_s0_4 rfl rfl (by decide) (by decide) (by decide)
def s5 : Shp := .join 6 426 s4 s4
theorem s5_ok : Priced s5 0xf00000000000000001c6cf0000000000000000010 :=
 join s4_ok s4_ok fee_s0_3 rfl rfl (by decide) (by decide) (by decide)
def s6 : Shp := .join 7 1090 s5 s5
theorem s6_ok : Priced s6 0x1f0000000000000000652820000000000000000020 :=
 join s5_ok s5_ok fee_s0_2 rfl rfl (by decide) (by decide) (by decide)
def s7 : Shp := .join 8 4051 s6 s6
theorem s7_ok : Priced s7 0x3f0000000000000001ec6080000000000000000040 :=
 join s6_ok s6_ok fee_s0_1 rfl rfl (by decide) (by decide) (by decide)
def s8 : Shp := .join 4 1011686 s7 s7
theorem s8_ok : Priced s8 0x7f00000000000000137f3f90000000000000000080 :=
 join s7_ok s7_ok fee_s0_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_0 : shape (Frozen.htShape 0)=s8:=by rfl
theorem price_0 : Priced (shape (Frozen.htShape 0)) 0x7f00000000000000137f3f90000000000000000080:=by
 rw [exact_0]
 exact s8_ok
theorem ideal_0 : fail (Frozen.htShape 0) ≤ 1/2^33 :=
 bound price_0 (by norm_num)
def s9 : Shp := .join 0 46 s0 s0
theorem s9_ok : Priced s9 0x400000000000000000001 :=
 join s0_ok s0_ok fee_s1_z46 rfl rfl (by decide) (by decide) (by decide)
def s10 : Shp := .join 3 50 s9 s9
theorem s10_ok : Priced s10 0x400000000000000008c40000000000000000002 :=
 join s9_ok s9_ok fee_s1_7 rfl rfl (by decide) (by decide) (by decide)
def s11 : Shp := .join 3 72 s10 s10
theorem s11_ok : Priced s11 0xc0000000000000001b4c0000000000000000004 :=
 join s10_ok s10_ok fee_s1_6 rfl rfl (by decide) (by decide) (by decide)
def s12 : Shp := .join 4 117 s11 s11
theorem s12_ok : Priced s12 0x1c0000000000000004ad80000000000000000008 :=
 join s11_ok s11_ok fee_s1_5 rfl rfl (by decide) (by decide) (by decide)
def s13 : Shp := .join 5 210 s12 s12
theorem s13_ok : Priced s13 0x3c000000000000000cb290000000000000000010 :=
 join s12_ok s12_ok fee_s1_4 rfl rfl (by decide) (by decide) (by decide)
def s14 : Shp := .join 6 435 s13 s13
theorem s14_ok : Priced s14 0x7c00000000000000242960000000000000000020 :=
 join s13_ok s13_ok fee_s1_3 rfl rfl (by decide) (by decide) (by decide)
def s15 : Shp := .join 7 1120 s14 s14
theorem s15_ok : Priced s15 0xfc00000000000000768550000000000000000040 :=
 join s14_ok s14_ok fee_s1_2 rfl rfl (by decide) (by decide) (by decide)
def s16 : Shp := .join 8 4254 s15 s15
theorem s16_ok : Priced s16 0x1fc000000000000021f4aa0000000000000000080 :=
 join s15_ok s15_ok fee_s1_1 rfl rfl (by decide) (by decide) (by decide)
def s17 : Shp := .join 0 50 s0 s0
theorem s17_ok : Priced s17 0x400000000000000000001 :=
 join s0_ok s0_ok fee_s1_z50 rfl rfl (by decide) (by decide) (by decide)
def s18 : Shp := .join 3 72 s17 s17
theorem s18_ok : Priced s18 0x40000000000000000a440000000000000000002 :=
 join s17_ok s17_ok fee_s1_6 rfl rfl (by decide) (by decide) (by decide)
def s19 : Shp := .join 4 117 s18 s18
theorem s19_ok : Priced s19 0xc00000000000000028c80000000000000000004 :=
 join s18_ok s18_ok fee_s1_5 rfl rfl (by decide) (by decide) (by decide)
def s20 : Shp := .join 5 210 s19 s19
theorem s20_ok : Priced s20 0x1c00000000000000087090000000000000000008 :=
 join s19_ok s19_ok fee_s1_4 rfl rfl (by decide) (by decide) (by decide)
def s21 : Shp := .join 6 435 s13 s20
theorem s21_ok : Priced s21 0x5c000000000000001fe760000000000000000018 :=
 join s13_ok s20_ok fee_s1_3 rfl rfl (by decide) (by decide) (by decide)
def s22 : Shp := .join 7 1120 s14 s21
theorem s22_ok : Priced s22 0xdc00000000000000724350000000000000000038 :=
 join s14_ok s21_ok fee_s1_2 rfl rfl (by decide) (by decide) (by decide)
def s23 : Shp := .join 8 4254 s15 s22
theorem s23_ok : Priced s23 0x1dc000000000000021b08a0000000000000000078 :=
 join s15_ok s22_ok fee_s1_1 rfl rfl (by decide) (by decide) (by decide)
def s24 : Shp := .join 4 1114583 s16 s23
theorem s24_ok : Priced s24 0x3dc000000000000157c6b800000000000000000f8 :=
 join s16_ok s23_ok fee_s1_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_1 : shape (Frozen.htShape 1)=s24:=by rfl
theorem price_1 : Priced (shape (Frozen.htShape 1)) 0x3dc000000000000157c6b800000000000000000f8:=by
 rw [exact_1]
 exact s24_ok
theorem ideal_1 : fail (Frozen.htShape 1) ≤ 1/2^38 :=
 bound price_1 (by norm_num)
def s68 : Shp := .tip 9
theorem s68_ok : Priced s68 0:=leaf 9
def s25 : Shp := .join 0 66 s68 s68
theorem s25_ok : Priced s25 0x510000000000000000001 :=
 join s68_ok s68_ok fee_s2_z66 rfl rfl (by decide) (by decide) (by decide)
def s26 : Shp := .join 4 75 s25 s25
theorem s26_ok : Priced s26 0x20000000000000011a60000000000000000002 :=
 join s25_ok s25_ok fee_s2_6 rfl rfl (by decide) (by decide) (by decide)
def s27 : Shp := .join 4 120 s26 s26
theorem s27_ok : Priced s27 0x60000000000000039450000000000000000004 :=
 join s26_ok s26_ok fee_s2_5 rfl rfl (by decide) (by decide) (by decide)
def s28 : Shp := .join 5 215 s27 s27
theorem s28_ok : Priced s28 0xe00000000000000aaca0000000000000000008 :=
 join s27_ok s27_ok fee_s2_4 rfl rfl (by decide) (by decide) (by decide)
def s29 : Shp := .join 6 445 s28 s28
theorem s29_ok : Priced s29 0x1e000000000000020a250000000000000000010 :=
 join s28_ok s28_ok fee_s2_3 rfl rfl (by decide) (by decide) (by decide)
def s30 : Shp := .join 7 1162 s29 s29
theorem s30_ok : Priced s30 0x3e0000000000000719d30000000000000000020 :=
 join s29_ok s29_ok fee_s2_2 rfl rfl (by decide) (by decide) (by decide)
def s31 : Shp := .join 8 4572 s30 s30
theorem s31_ok : Priced s31 0x7e00000000000022ce0a0000000000000000040 :=
 join s30_ok s30_ok fee_s2_1 rfl rfl (by decide) (by decide) (by decide)
def s32 : Shp := .join 4 1287692 s31 s31
theorem s32_ok : Priced s32 0xfe0000000000018491240000000000000000080 :=
 join s31_ok s31_ok fee_s2_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_2 : shape (Frozen.htShape 2)=s32:=by rfl
theorem price_2 : Priced (shape (Frozen.htShape 2)) 0xfe0000000000018491240000000000000000080:=by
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
def s52 : Shp := .tip 25
theorem s52_ok : Priced s52 0:=leaf 25
def s53 : Shp := .join 0 622 s52 s52
theorem s53_ok : Priced s53 0x2710000000000000000001 :=
 join s52_ok s52_ok fee_s4_z622 rfl rfl (by decide) (by decide) (by decide)
def s54 : Shp := .join 8 1201 s53 s53
theorem s54_ok : Priced s54 0x1000000000000000005ec260000000000000000002 :=
 join s53_ok s53_ok fee_s4_2 rfl rfl (by decide) (by decide) (by decide)
def s55 : Shp := .join 8 5011 s54 s54
theorem s55_ok : Priced s55 0x3000000000000000021daad0000000000000000004 :=
 join s54_ok s54_ok fee_s4_1 rfl rfl (by decide) (by decide) (by decide)
def s56 : Shp := .join 5 775120 s55 s55
theorem s56_ok : Priced s56 0xe0000000000000001c2dbc30000000000000000008 :=
 join s55_ok s55_ok fee_s4_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_4 : shape (Frozen.ownerShape 4)=s56:=by rfl
theorem price_4 : Priced (shape (Frozen.ownerShape 4)) 0xe0000000000000001c2dbc30000000000000000008:=by
 rw [exact_4]
 exact s56_ok
theorem ideal_4 : fail (Frozen.ownerShape 4) ≤ 1/2^32 :=
 bound price_4 (by norm_num)
def s57 : Shp := .join 0 92 s52 s52
theorem s57_ok : Priced s57 0x2710000000000000000001 :=
 join s52_ok s52_ok fee_s4_z92 rfl rfl (by decide) (by decide) (by decide)
def s58 : Shp := .join 3 622 s57 s57
theorem s58_ok : Priced s58 0x100000000000000000025f20000000000000000002 :=
 join s57_ok s57_ok fee_s4_3 rfl rfl (by decide) (by decide) (by decide)
def s59 : Shp := .join 8 1201 s58 s58
theorem s59_ok : Priced s59 0x300000000000000000633280000000000000000004 :=
 join s58_ok s58_ok fee_s4_2 rfl rfl (by decide) (by decide) (by decide)
def s60 : Shp := .join 8 5011 s59 s59
theorem s60_ok : Priced s60 0x700000000000000002268b10000000000000000008 :=
 join s59_ok s59_ok fee_s4_1 rfl rfl (by decide) (by decide) (by decide)
def s61 : Shp := .join 5 775120 s60 s60
theorem s61_ok : Priced s61 0x160000000000000001c3f7cb0000000000000000010 :=
 join s60_ok s60_ok fee_s4_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_5 : shape (Frozen.ownerShape 5)=s61:=by rfl
theorem price_5 : Priced (shape (Frozen.ownerShape 5)) 0x160000000000000001c3f7cb0000000000000000010:=by
 rw [exact_5]
 exact s61_ok
theorem ideal_5 : fail (Frozen.ownerShape 5) ≤ 1/2^31 :=
 bound price_5 (by norm_num)
def s62 : Shp := .join 0 48 s52 s52
theorem s62_ok : Priced s62 0x2710000000000000000001 :=
 join s52_ok s52_ok fee_s4_z48 rfl rfl (by decide) (by decide) (by decide)
def s63 : Shp := .join 3 92 s62 s62
theorem s63_ok : Priced s63 0x10000000000000000000de20000000000000000002 :=
 join s62_ok s62_ok fee_s4_4 rfl rfl (by decide) (by decide) (by decide)
def s64 : Shp := .join 3 622 s63 s63
theorem s64_ok : Priced s64 0x30000000000000000003cd40000000000000000004 :=
 join s63_ok s63_ok fee_s4_3 rfl rfl (by decide) (by decide) (by decide)
def s65 : Shp := .join 8 1201 s64 s64
theorem s65_ok : Priced s65 0x700000000000000000660ec0000000000000000008 :=
 join s64_ok s64_ok fee_s4_2 rfl rfl (by decide) (by decide) (by decide)
def s66 : Shp := .join 8 5011 s65 s65
theorem s66_ok : Priced s66 0xf000000000000000022c4390000000000000000010 :=
 join s65_ok s65_ok fee_s4_1 rfl rfl (by decide) (by decide) (by decide)
def s67 : Shp := .join 5 775120 s66 s66
theorem s67_ok : Priced s67 0x260000000000000001c4aedb0000000000000000020 :=
 join s66_ok s66_ok fee_s4_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_6 : shape (Frozen.ownerShape 6)=s67:=by rfl
theorem price_6 : Priced (shape (Frozen.ownerShape 6)) 0x260000000000000001c4aedb0000000000000000020:=by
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
theorem excess_0 : excess (shape (Frozen.htShape 0))=0x4dfcfe4000000000000000000f7a35d342d2900:=by
 rw [exact_0]
 decide +kernel
theorem joint_0 (A : Scan (project 120) residue) :
  pr (fun o : Shp.Orc Node Answer (shape (Frozen.htShape 0)) => ¬ Ready A (shape (Frozen.htShape 0)) o) ≤ 1/2^33 :=
 ready_dyadic A price_0 excess_0 (by norm_num)
theorem excess_1 : excess (shape (Frozen.htShape 1))=0x55f1ae00000000000000000012cdb193a7d6400:=by
 rw [exact_1]
 decide +kernel
theorem joint_1 (A : Scan (project 120) residue) :
  pr (fun o : Shp.Orc Node Answer (shape (Frozen.htShape 1)) => ¬ Ready A (shape (Frozen.htShape 1)) o) ≤ 1/2^38 :=
 ready_dyadic A price_1 excess_1 (by norm_num)
theorem excess_2 : excess (shape (Frozen.htShape 2))=0x612449000000000000000000190e0828e480c00:=by
 rw [exact_2]
 decide +kernel
theorem joint_2 (A : Scan (project 120) residue) :
  pr (fun o : Shp.Orc Node Answer (shape (Frozen.htShape 2)) => ¬ Ready A (shape (Frozen.htShape 2)) o) ≤ 1/2^44 :=
 ready_dyadic A price_2 excess_2 (by norm_num)
theorem excess_4 : excess (shape (Frozen.ownerShape 4))=0x70b6f0c00000000000000000241c82bd37fdb00:=by
 rw [exact_4]
 decide +kernel
theorem joint_4 (A : Scan (project 120) residue) :
  pr (fun o : Shp.Orc Node Answer (shape (Frozen.ownerShape 4)) => ¬ Ready A (shape (Frozen.ownerShape 4)) o) ≤ 1/2^32 :=
 ready_dyadic A price_4 excess_4 (by norm_num)
theorem excess_5 : excess (shape (Frozen.ownerShape 5))=0x70fdf2c00000000000000000241c84e2c36e300:=by
 rw [exact_5]
 decide +kernel
theorem joint_5 (A : Scan (project 120) residue) :
  pr (fun o : Shp.Orc Node Answer (shape (Frozen.ownerShape 5)) => ¬ Ready A (shape (Frozen.ownerShape 5)) o) ≤ 1/2^31 :=
 ready_dyadic A price_5 excess_5 (by norm_num)
theorem excess_6 : excess (shape (Frozen.ownerShape 6))=0x712bb6c00000000000000000241c8539b94f300:=by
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
def v43:List ℕ:=dS4 0x10000635e22021083 46 0x3fffffffffff 507 0xc6c392b7d3b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c36c2482f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c3459139b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c31efdf7f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b0be1aaf6b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c2d1d78ae400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b0aad117e50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c284b13bc40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c25e1e1f740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c2378b0a9800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c210f7fd400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b07a993dd8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c1c3d1f900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c19d3f0218000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c176ac12b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b054064ab10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c129864a500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c102f371600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c0dc609fec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b02d73757c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c08f3b137000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c068a8587000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c04215a4e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b006e0be39000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bff4f05454000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bfce5db74c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bfa7cb21b400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031afe04e24e70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bf5aa60d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bf34138de40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bf0d811640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031afb9bba98800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bec05c3d7400000000000000000000000000000000000000000000000000000000000000000000000000000000c6be99c9dc4800000000000000000000000000000000000000000000000000000000000000000000000000000000c6be7337829c0000000000000000000000000000000000000000000000000000000000000000000031af93294c19000000000000000000000000000000000000000000000000000000000000000000000c6be2612e5b0000000000000000000000000000000000000000000000000000000000c6bdff80a270000000000000000000000000000000000000000000000000000000000c6bdd8ee66b400000000000000000000000000000000000000000000031af6c970c9c0000000000000000000000000000000000000000000000c6bd8bca05ac0000000000000000000000000000000000c6bd6537e0600000000000000000000000000000000000c6bd3ea5c294000000000000000000000031af4604eb1100000000000000000000000c6bcf1819d7000000000000c6bccaef961400000000000c6bca45d963f1af1f72e777
theorem c43 : lev 0x1000031af0c2a2293 0 25 t0 t0 v43=true:=by rw [← ShrincsGolfCandidate.Match.Cost.Folded.same]; decide +kernel
def v44:List ℕ:=dS4 0x1000b17f7c2c8feac 51 0x7ffffffffffff 656 0xe2aabf06fe761d38fe37bb8ac3bd9854a79ec87b45e87b636b0fab619a1e8721f8e0f0b1ca483f2db74a5b8a87da8bda93bda0f9a4fba15d141f08b32fade083c245469476a87b1b8c0596da0f53d05e534541e84c6dd2ad503d147e95005b07c817a3d37820f720c4c4f9881eaf73e46b09c3d00c515a9df879cc5739ba6d0ecdfdf9a5c421e834c8db93d83e348094cbea08026dc4c1a29105f96ef155f421009692e30c4421248bec6338837b047a994d1053acb82047c1fa255adad3a440b1e1078275080c2ed45e1191002cfe5af6921ff4693d9358c4029734acf43082785917a2dd101c87b511d42200bd420810d43e0542bb5f0f0803d730837150d155ede5f8c61ad4416f20190369afefe852786e3ddccf60f80dd1014142a801b93b044cc42036e5dfb77c5e06d2b154078c00d1dec514754a1b1f4f87d604835f636991db606b75ecb7fc1d0d6306cea2afa1ab429ca92968357f806ab3b186d05f45a8c440d8aa0130186e1ae1cd920a7ac3370dee8a59506b45071edda20d636c4c0d4ea1b2ef7f3e007c37db340b99ef071f33557a0bf0e6677f87cc2a1ce572ad1eb9c39ae79d2880f872cd9a3994500dcb663acfc321c85e73ed76e038afcb9ec755070c431217a850e08fcb284c961bf9d6412ec9c37db57d07ead870d5768bbdc90e42eb7adfd6e1b1d89fe868b838753b14f1620706d670b5f210e063a28075fe1c3b7f975ded43a0b443a6e7a076cc0d3b79e20f117512119ee1e4886bb17ea83a52a9b64096078f8e2ae010f0f071ae74ac721ddb992757f2c2c7fa3fee18c058ba90f035500b0eecf6988de1609a7e462c382bf76fd08cc0057eaf34a22760a643bfe8b59e1690d67af9d702d023d0ad34585959861f8e160b19acdcbfa6e16195da83e8cc2c2ccc80ac270582b07b6633c0b1705956067416ae0fbf535682e6497db2d4105979fb0cda5b0bf1639299c1e17f0749d602382fe94b693ec885f7510a203980bdefc3bc4632179b8b7be9d102f04ca1f63fa85da30536a1110ba7499ef092e1737d4e00afd02b9cdcf3070285d351318ba2f0b9e0301ed29017451f5acc3fc2f5fe1e8389585e4afb36db3a0bb68c24dd18417501c0a7bd0c2e914800347985ebb8b82feac0b82c81254e6618c864c6f40443216d34543f606489c9be61480c8eb78643eec19069bb11e9f431cc7d2f71980630bdf6448df0c50e3a1434061889b92d727182e4b2da124510621e568a10dc0c37a11b66d22185c6f99cf07c309c7afd3fad86222f82720bf0c6cb6c3e1c6018a1fb408d52430fee83661ea85cbeae140d890c6b513e3b6bc196a3cd9a6b2033c956b12a4b868cd90300f420d2b6a54e14681a582fac73b183486d5002b490688cfd897ebf0c5be3a82693e11647424f8d4c229a937212050450695274670089a69cc9759211230d3b8d0d4223493728fd384458b11374940884973317966110366f0b0e74220b637837150448edf4b40f207cbeff0c43561190422b874b822d5c4b009ca84549fd0e8d8508a395669dbe41134baaf2050022a6617a4d470468bc7aa939608f25e179b2ba1224077a65e5024a49f140519849a07f627c76087e47d63f87e12a8b82eddf74252caa89365404a46450997e4093b8f7d0517c126126d5addf424a893291d07048e7519c45d20916f16723f6a121e244b31ba424131f2880918482d7d4837790814cef3ae05e1228ee5d42dc4243dc4eb783a84832228e27aa09122e807fe54126b14c4824d424d47656e250049360f8e0a1c0916fd1c138261237849ee380424d65c52163204b0bee59328108b9086cb5dbc136a8273cff48271cb2f2640204e484d89a52509cf2059da7b6138b6ebf5471027026f1f4d3f84daa6572ec7509aad6be7cdf61343dfa71ef8022c6bf8e3bfb04d687b66dd4f099bf10a0f8c41331ac119621c262bb60e381784c497db3d994097fd8144a86e12fe6fa3e0fb025e62d3ab1c004d110cd2373709b43cf8ab5e811a787f397c7026c312ec4c5084d4fa5bc581f09c5af0e8093413e4bec8eefb4285e828e97d9851a27ace2afd0a45450aec5dc149cd872ff7fc29365e7bff5d04b34ca5c1ff20a5d5ba7410dc14a35d34944f828ffcbf882ac051b80c1508d10a25ffcf9b84c1443bc6daf724284f3c4eefaf0508be5cf3c4608f4b840200261456cde843848288834c5d44d850d0bac0611a0a45606f8eb4a149d15100e54c29031e4251c28522f2431dc6a0a75b7301129213515d8d37c782b8be8cce226857b5ba1b6ac20af845cef3ab40af9c136d1bdc15f2f95d84e102bccbc46e5aa05760e269a9940ae3fa453477c15c0db50369a82b7527c62a37056a4ee177f4e0acc3760fd15c15879c0d774b02af87c674cd5043deb802f0020ae281293e6a415af8e8b481482b376ef76cd90562255bc0ca80ac4c820fc5f8157c01cfab8882adc330245d405585fb0b14d00aaaea03841d8155189045e7782aa904bf9e61055306b3a294e0aa24f6251a30153e47de56f382a7e1b1992320564965c0f77e091696503f1e0160ae5bacfe682bd6e304052f05740d6d95f900ae41ac2d41f815ebc8418eec82c45727198610594ce370e1060b401bb04948416a862b95c3902d935ccec17d05bae3818fe640b8485d2952441715fc802c3a02e3a0328b8b205c79ff068570099f4e99723c417630446104602ec0e5f61b7605d3b3fe2768a0b9d7f2e46394172725b270aa82e26b9e2a60505c003a0917740b76a57c95fc816ea4e7c5a9c82db30242180805b270237d7900b5db7a4a3f7416ae3d7ccfc202d44d1abd9a604557491691ec0b83d473b83b016f82638f2c102dcd324efc5c05b5d87f1d2b60b64fc95e148416be85e3ba7d02d68e28b60a305aade1a1c6580b577563d109816fbc9bda00902e708ff76f8105cce1985ade60b9c608f5496817635bde463782f32b1c39fcb04df0ed323fc80c2d6be933a181882c80bd3f7031344587f3bf062aad4960afe0c5a1968a388c18b7725826ab03169c3b28a43062b70e8b71d40c515a7853fd41894adcd44c883113bbfd5d30061f8717478780c364867295d4142ef8df656e83150b2ce0f67062382b7e49be0c3b0861cce84186013963eb583098bfc7f439060ea3d2fc3a60c1554c2351c8181d87b990af03031c1881c48060390f93632c0c0284f27000817fd7ab7603102711ae6966460616a49dbb0400c25b220a2f68183edf22d1e1830b1ecc326ef0628a93006cd80c6439f9ef9c418befefa0ea3831c6fb6c812d0647e8e32c0ee0cadefbace8581993d07dacfd83381046d964a067903a5759180ad071317f5081a7846e70613034eb7f4dd3b6069b54d84cf360d303e79eed981a50004fba370347aaba558a0068a461d6eba00d0a3df5b8fd819ffcf766df6033d7ee6f8e0b06763ec6eb1a00a885b64de5bc1a2c82e2ea390342198258dcb067e11fe903c00cf188d3d567419d09364700003381d634a3b2066ce2386a0e80cd44836e7fe8199f7915dca103330da9a65cb0664bafe2b2140abd127994f4819ff1d2699e8834d9dfdaf58506bc6b68ed4b60d92fd057e0101b5930467f758370f317a5fb506eb7f5e3a6320de58e2ecadf01bde24b4a0ad837cfc347fb3005d8ca5d3bffa0e2d85cabdabc1c415f3078470384bea8aeeaf07026123383a00df6abfa99b101bd1cf8b19548376fb91361a906e7e146c52b40dc4b7b1b3c541b755e24479e82acd5799407206fe0cecd28360deb51ecb42901bb9e191515c8374393f67c7806e35c6cf97700dbe6b9e9bbd01b6f268fa2c8036c8f41ab39606d703c72e0a60dab0bae995f817e794fc9d87839def537b50d0749631c441720ead4c06a7cec1d89d03bb03c83b5ea43367c907727090a188a0eec398f6b7041ddcaf13e3540328cb5c87513079416e19553e0f16a7062d97c1e09b039762103bdc79b088ea0773c895449920ed7cbdd6bad01d9243d9ceff03aefb4606deb075803ecb34e00bb53f94ab0f01de7385774f783b81470cfc830769471c0daf20ec94670914481d7ccc897f8583ad5e4d62b0007573a8e1e6fa0eaf55a36a8401da3d53619730340556848ced07f6d96bb40141001e0fe55ca4201a7ab5f8e68404d7c4fb37f0809d8d5f9118100edc141f190200c2cd79922840093fb6ee4f06c8823726996102f3b3a2baf02029ffbc0d6d83ff2615b6c0f07f41963801ac0fdd08830e4441f97960b5b4083ef3264cced006682a77b30001001076b34ec81fe77f916f2183f8be85f19c307e9e347239c80fc72dd8fbf8c1f7a9d6b1e2083f5f0cd056a206f4ef09d17ea10f113a424c0822453f8ce4a9844d3acd0336508a17247c36ba11429fd3a9a342277be67ee43844cb9cda5c49077434eb809821169a07e417582294c3ef0e05844c4a97dc6a50890d17a5bcaa11099548ab42021e8004146cc843a5d3c0a47606f092cdd8e62113a8d3e77e54223d622b4aca8445fdf6f18010882e64a3bf221104c93ff25182286b57907d004637b6dcfa0d07e555661c5ba12b55aa30bef025859fd6a47c04ad0929e4e6f09532e74e1f86129b52ef7b39c2100a53b1d2d84ad4dcbf5ab0094cfc6d1685a127523ac8d5c424bf1f95a9988493096b3575209193539ddae80fa621ed6b42424f98593e1a5049838dd85075092ca14e480021243dd85cdb6024c3ab1bfdc7042a59dd40b4809a8406c9beb613e97f2db0dbc28377172231e85089260aeb450a09273104e081403b589798702442eb12bda805071844b64a30a015417c4cf413dae177fd144279c6548a23a04eb445cd1747089ee6838a0e813f1611e294b827c7a071b44704f20c11d38ba09fbdf596566412b77fb56ffec29e4cbb18c9f0548aadc7a4bb0add54ec7ea2215d784387839028454528f010857a7b746a7580ae077501bee2159cb1a62e2802aea60ce031384e08068fb51d0acae1c4d8738157cabc11a3242ac8613882218553c1531278209db83548bc4615ff5d2973b942ccfddf659ac05b0dfa2319080b9e4bb88d110160bd7127eb742fb6c98e055685eb04c0dc3040bc0e55121796176401237368c2b79d8f15deb05da3da2742db0ba775e199906173a814ab874c2b75907d243785f797f53c6230c2ea1638a76818c4e6ac4d3d42fbd8d5ea168866bc412185ac0cf69c1a888da19b6265be21d430dbb81f11520665b8009a5b40cb5db98b626c194d3c3848ad030026a25a5bf865f2e07934dc0cfaa018706ca1a91acb4bdd383425d597b0f206e361f45c9420e16d1806a1e21b128057ca4e838577f36063406fd2de4f691e0de60f88e438c1abe1ce735a0c37dfebd083758723f165f70d70e185aae1cf221df8b935313d03c6a083193e1077a65a779faa0f8be3892cb221ec9cfdccc1583bedf319d97507a4a0fa8ac150efaf89f3795e1f9fa0fad175040d9cacd35ff0800cf2ddc2c310bbc5ec0b1562223907b4bc20430c758b41bf887dacd98532310a28c3e1ee9022d6e32d85fac47aa1a9f896608fdd72fd3555127a664538ece24e0116a921bc4be2422470bd095663856f57a1316e86c473d2273681e7c59945131ba9202780a34768eff0ae14c51de14c74829e3d0281245055be21b7908f8b0dff985613516d1699d7da082df6a5c5ba4805c7a814ae01d0bfa2b688537a18af6515071743377a1eea8cf86840c1bcf72a8d331c0d5df3e1c0214bd4ab563a6a44901921476f2bf169f798f245cbbe1ada2088d6c4c879e4416c8b9f4a608c43c87a99c392f3b6c883d0f27f74a12f90905547d250a56a8ba021ae0fe6419ca57fd897b039b2edd04b4b8879e34ee904a9574660526ab94b03326be9be8
theorem c44 : lev 0x1000031af0c2a2293 8 622 (full 200 v43) (full 200 v43) v44=true:=by rw [← ShrincsGolfCandidate.Match.Cost.Folded.same]; decide +kernel
def v45:List ℕ:=dS4 0x100506b0aedf3326d 53 0x1fffffffffffff 956 0xd2d75a955e8a8671303384ed6c326216de4548e1a0cfa3ede83d0ca5cc0a532c3868cf11fa98dbc333a972efa3b01a2c9364f60f50cf2d6d3615f6063f5ab5833bd03236f80cd1be418ea0a66122170cad5942fdbf38634d2df8716bc331be140870fe18c7e17de2c960cd6207b0edee063d29372dbe98316f99903463a1829d2a20fc380c72eea21900e062223eb9fd15432422cfc30dce18ebd5634924f0ca5472a3b84286504d4ba0586032c0848f0731e1874436bb77e00c2699580ae1986276966a0f17c30b489a10515418baa8730f33e0c2580e3dfc548634e7bba31e8c308d9d172183c1905b145dfd000b9c8489a37b305fb85f573fef82ea5a82d02804180371ffc8ec40bb7c162900178606cb7f1421202f19eff30333218338ddba5b920bdbc344ac198861ab504bb6cec2d4b217af5af61740c1b2d3be20b684dfdb8a2f05ce3a43ec759c2dcfdc2ddda7c172094ef38f410b983c939c91d85f65e4eb251802ee0905dbe1ac17da47632c9cb0bd8e612acb8605a7dad3e9a9982d981c38493c816e6622ea65d20b5f515db463185c8bbf12209142e03940064932172766ceb93f10b9c074d4881d05c90c9a9abe8c2ebfce21733c81729475e0b69f0b03a9038a812857e0c2ee4902c2c0d919b4b576163ce82623c710b063325f147b8595eb721c2b0c2c5c46cd14430165a4c065a75f0b2c9430a1bb1858fa555a651982d2d767a6bff21671c60d3da2f0ab2cded7f8df05510ea7fb3ed42ae744ca5836c1564449ec37890ab31b44b6a12055e36c981a2802aa5e831dc2bc15aac7212f5100ac09918e8a1d85737b34d2453c2b5dcf7e4cb3015e87bc7856670a4a89152143b052f0643477afc299354c22771c14e7051a796a20a91c6eb594d705447a060b48a82ab9e993ef7c615304e31342590ac561c462cdd85567918d532842b1e16b7833861554b7274961e0ac97934706078563a2e05160e42860b41fde328143fe659b80980a1fac2e928968514e0c8c75044288d463ae6d5c1470a380ffd980a1f14c53690085242eac64411428cbf8c7c855814a883bba1c720a3d7605837ec0531fa69115ac8293003d42868a14e605b353d3e0992b81e12a7a04d64adcd2e19c26799dce054e813902d1c780b209abfa928772c84eb6ac243633426df624f3606a13bf7fe0b07de09c44b1df329c84f302bcdb77b82772c950c61cc14199e7561d0809f77e738407985139530867f3c284f724d762e612ed5291b84e20961f7433f50b84c5037da5818425851720bc41a132594a8c9ed6097ebdeae2fa684d18b3d63723026552e36afab81355ed75ca1a209a6c94f087f304f10829fbf7f0270eb940a7f4813b8af073585209cd66a39b5b604ed830f297068274843fe1ee1813b1f2e5249c208fe6e848da49848f0bade96c4423e765323032012192f532e62708fc452962da6847f16f169e49c24a74dc5f94f81226da1f871ee092ad77b06ea9849a9cd345dd18248c74b404a8c128bb16483e060935b259d7e1584986e84c4ca38255efa3377a74127b31837b49e0962b49e2e08604ae9f3261da0c21efb0fa9909411474b9677fcc088a0fa2e203884593d53d93ffc2240a1aed1ed41171c9f22174f08c72a330beee045f3180f9fa8c23b20ca2ad90611a1644969edb08fde6b7aa4428476c2c90cc53023daa574b3ca411f9ca36e091f08f83ac36acd80490b6be0a50ec241e25d9d716c123577bc104e50921b24285330048670449630c021323f98a21821029f034ab324084d547154a5684138f099ceff0213252c0ab9ca106ef29e721a7084b77ccb6de004261a75070ad0213539b986a3e10c638aba4bc9084f7e3b1dc208432b900713d502172c4d6832a01110bdb3f448e086bcd3da6a0a8446b35b5163ec21ff3ed0cb38c110f491c807c20897cd1cac75c8438671e67f82422c5fec389d68111e799fd4ffe08bd58353805003d717e752c88c1f69d5aea8e660f87d70b75e1307ed61d7bd2da83ec4d8c7bd9481fa0abff806320fdb04f84561c080af71f8e4b003fe7443ebf26420582219c65101018125d7d1dd081c4b009249b040c7265b8e028207ec4b036958104a510011e73080db58f4d32c04187f352c02982077cee430d621069b2125360d081c7f9d81dcf04214692ffca7c208cfeb1334ae10a3220c8b1a70815b14ecda64842f11953daa1c1cc0fc73f3f980eb30489337d50735cb2bbc4d603b2922f6eba441d1b393376bda0ed7c4f8ac55607566089f166883aa513e45a9e01d9eb510aed020ee108e824a00076d931f199c683b6469911f2981de47923589aa0ee541e7c6fe6078d63b101fe103bfb710c46ee41e90ad10beee20ee82398051f207bf2909fdcae03d1a8d9ac7eb41f40ab5d73f960f65c74306f5807e3b923c385083e1bd3460236c1fd0993be4a6a0f68f08730cbe08064c9b1a4c683f00949d834d01b9e7c0c341bc0db224985cbde06fa0f14e60600378e8b3b852941bd9a132c5f740dfc2bc7b85f606ee231ba9f790374d48eb1dfdc1bb6acfc0cff40e1bccd038ff206f6c7fa3cb4d037fc946baaef01c1c2d6d627e80e13e68316e17070727f7e6ecc8382f6501232641bb172d45c9ba0e223441f77fd070e2eb17d17c0389154703bce01c4643689d0ee0e28a2fbc187a071ec151465e283911ba2a0f3b41c98251b078560e119c414ac680738775235425839d387bf52fe41d1058d658d040e8a2637407a807484cc35a7de83abddc1ed2a901d8156664ea100ec6fe3806df10612bc753c879831ec7ee9f67a418f34d92392b80c8e54aa79f8b06423a86b55538326e30f84be38193e6983866640cacf153f8a2c065f2b0b1af3e83303a9c62f89c190db7ae94fe00cdecaec985550678f3994484e833d5450e3ab2819e92da2824040d02de52ef796067c1ded8a50e03443386e099c81a21e222a3f580d109bdbd66c5066cfee53a7dc03489e24432f601a5ea069120c60d25d50e3f334068f91743bba7834b83089ad7581a51e5714d01e0d365eb288b4d06a27c68378c8833b09e984e5ec1acdaf60cf0360d6886414a07b06b6a8e9138c28361db063e214c1af7286fe6be60d8ec625301ee06cbc01a96ef383667b908e3fe81ab6f50a972180dbf9e748e13b05829c332326582c3fd4e3319c8161cb52c84e380b1895c79edbe058bda0ffcc6a82ca60e0f1f3ac16543c1eb97a20b4201654fa28056e17550677a02da971f3bc2d016ca9912ab5d80b7df08b2edaf05bc5904142d782e434e6728f8c171525e9edd300ba2c2bf5a44a05ccc6ea5c72f02eb6e4887ed34167b9acec8ab00bcdfd73cb5ca05e0e5324ebb282f53eff879ec4178a7d8182a160bcd7189bd67b05e5c0b48ba9f02f3defa242a8c17b4b14d79aa60bd6ab2d9b9d705c3360b849bd02fd26f4b1b81818117cd3575260bfc121e099b70608bd31a18490300e941fa3514183908a4670200c112a2c41907060d7097d196602eb664a84e2601868645f6b0f40c45fd4ee3c28061ff83caffbd831515a9f268a018861e4b2334c0c55adf50a554062639a85972f0317e1019e44f417cea77a139080c79ac2fd7cae06479bd22ff5c8322bb965b2b5c12f5199f71c740975f8ccaa62004c389d1cb56a026397795b34a41316a7e49753009a8adfa6f30f0493858423fde826f9cbd2468141373ac3bae9a609ca922cdd28004e875d45b9768272f3a5c5d25813cb99fe0d1d809d42e7be0b0004f31d079887e02764b2771ec6c13e0f0a2bb894096fac832aa2b0501440e6e9fe82845fa0b59c401412bc6727d320a211b018a7600509774fa3287028a147cddd600143f028e855620a308cc21a27a0518465a61b6e028bd67cfd73fc137531395a1080a4429cfabae9052aa391a2b0a829142d4a7325c14b08a895e0ea0a4306803e917052a313fcb27f02925d8041621014a08d82432960a558a6130c4504e6fbfedc5d0029e0530b91c9814d85fb6b0ab40a84f5c2c58fe053b9d751ec4682a3eff212e7fc1509947fcfca80a9c83ab2652205496792192b602aafa7af59374142d2668a0cd00ac3a9516a7e6056286cba0ea502b2857c1ea06015a9d66a8b3f60acd1f617616a0570c04f69e9d02b60f329967e415f1e07ae974c0a5c394602304059427910923c82cbd9a4d12ec816c398d41e0b40b617daef738c05c49238b4d1a02df46a1339ab817388817da8c00b89683885553058c599440a7981f14b7a73e2300f89bf02431dc07d46359c442803e180784457181f119d42b86980facc98e6173a07c350b4340fb03e0259a418ae01f4678e7798a40f833efad572e07c050b0aee1f038d1e5cf370001fb7e94c153700fcfd85a9b37407e60e7bc536803f45811ceb6381f9710b3e6ba40fcdfba5596ec07ea8b9965f8703f4787cc415d01fb1889c535e00fdea2cbed96607ee58fa524fe03a5a60c0c57b82020bfd41a794100a20a80daa0080b18a375461040450b1497a1020194516e3cfc10116c9f561220807fc2c3dcd70405c24443450820324e16a6d9010166382596b00814217c5fe0103a7d1b7a39cd020bcaf293a7ac10643edb4bf7e0830d280a70ef041cbce6c2531820e73a299dcfc107e378231d1e084534056d36704236e9a1a7f28214b4976e8f8410a93e4b6dd1a085dab838209f03d33f2108977021fdf7d5fb688110d564b15bf00886e9cde73720448f58af137d0224697ec3dc00112b0e5a7292008979619efa07044dc1991c53b022852284729a80fbaea9c39f7408c5b7b9fa0d30461a6ad31aec823355494c693c11988b23e3bfc08d5ba11ab328046b6ad7100f10237ca2bc575ec11c3395557d6608e8bde7d10540476044be027e020c15a4ac6b30121c69444acb0090feed24778904887198a04e88244cc4ead4fc01226dc7362b6c090e579779d0e0484d293750d40242e9c074c88812195fd74d48a083aa991342ac049815c89944a824cfc3338fee01265756ac98880939e446f55e2049c3c13b37f902509506e0fcc81282943520718094a5dbfeed700438484d0f4d8825c43e871c9e412e3bf1e088e0097332c9ab9ee04bc98672a51b825e4e5123538c13055580be390097d2bbe2084e04c1889a4533f0225d558ee7780135e582e3ea4009b5ec7d5dbda04dbb3886a30e8137e531133c6809c5ceb77b39204e4161c3e9360272bf2af68390139b445fd30d409d538a56a8a404eec5bcc038502782b50800b7013c8127bcd03409e736f678b2004f65c8686a0d02002aabde7970144112d49c3d80a208ba13afb605106b3c853cb02883f92a325401454a75f38ab00a2c0abaefea60516861b396ba028b8b7bb25fb0145e8938a8b580a3372644e38c051d49d168d12028ea403bece9014731e415210c0a38b16b19508051bb08ea14f7028e4f3e4226b010efcd7da6a200a5e7130c5440052ebac46d21d02973ff6ef040014b98166841740a62c7a43e628053346236662c0299e5448d63a814d1b6929a4900a6a753b31d5e0535effcf4430029c480a7b85a014ef7ce359d1c0a798594ffe06053dbd4ebf4df029f5c3a6dd39011457bdb581d40aa759b317528055697225666602ab257ab039d01557482ef77680aab26e058a56055574a4fa2e102aabb399d5e20155633e0fb9bc0ab2716c133560558979410b8102abb5f7ed67581559e11e5c1e80aab89d03761e055566499b07b022423cd5afc5015b1f7d0717280ad4cb5fa21de05699a722b77102b4bf68db24e015a6be84838140ad4823c6a580056b12af3139702b607c7eee48015c046f9e1d640ae44745c26a60573d6883d0a002bad1f461d6f815de8eab3cc3c0af373f5e909c057bfbbaf9ed402353eb2ac63b81662f304232580b36b77afa086059bdd887b50202ce6687a01a3016781880897040b3f3427254c005a167ebd179102d1bf38523f301697023d08b640b4f7b0684cfa05aa5f98b5e3702d65ac54cc61016b83adbfebf0096cd58ecb66e05c473e0eafe102e23d93f272c01717bccea96680b8f7f37a179805c9f13baa70302e6319fcb3348173c26cef99a80ba42fa5c143005d6fe3438f0f02ed0a9b3c932817752c3a1a1880bc121344762804cb592f5031b0300738f9518a018051f3f9fadc0c03f30fffda40602e2df5c01c030207fbf921b018157d9c01adc0c0dd5d1f085406087ec731d970304e5bd266108182b0fca95ebc0c17435ef8f7a060bd680e01cf030631b3b96e5813fb3228d9ca00c4ffb9cf18380626e093f4d8b031279ad8fe2f8188d3adb1623c0c47a189a0cea0625a766625dd0313d14d908e7818a73d0871d5c0c5816f5bcbca062e6747d0e95031862d11bf9f014cc9865dcf040c9cf2324047c064e2403bb8db032712a8f90410193a0672e6f300c9e37be492b0064ffb8c7ac500328845f6efc28194707d5287a80ca34f81eeafa0651699efc8d00328c6c47324c0152ad645a256c0cdb41753ff0e066c76f1a78c303360b101e75c019aa5bd6c41000cd543ae4fb7e066e2163c9fce03390973d7fa0019d9bb872aa180cf6331acde1406801064b529402ad40b7f276f01aa5c575af1240d5659f36905e06ad8bbc3b02d03582fed85b5401ace90d5345900d6e5247cab6206ba21395385f035e0cde47f7d81af89cb67a8340d813e4d2f58e0588a7d1f0d4103745baf5049801ba190da343400dd1f32059fee06ea66e2a9ea103757a8aca8ed01bae2ca5608940ddd5ff56f54006f2cbc4b9bdb037b8a3a8ed5d01bedaa99707ac0bfdd5d894a58072220704285e039186f39f62c01c913441536040e4beaa3220520727b441820340394299915a1d81c9de680de2d00e4dd862ab0760600f4f5e2ce703a49ecfeda0a01d196872e034c0e89aca9a6f9007468bb5c30d303a3bb24fc3ec81d191b38373c80e8e507287cca074accc20494c03a73ebf3ad3d0187e57054e11c0ef334a3ad67e077898a240ba003bcca667632781df0750df89440ef9f90334efe077e1d5091d9b03bf54e36480d81dfa46740a0980efeb086639a20655e53f0275503d518677dd4681eab05a012c140f5768f33f04207ae24a02f03703d7c6f4fe2e681ec2debb390600f6de57e7768207c2fc36f5fcf0342525fcd25b81fe8b295444f80ff87e831f98807fe8834ad8cb040056a7c0b27020193ce319f201010d2f5c5fe2080b5e87d8abe03786cdf23fa0820ddf00c0656c10782c5346812083e17334c1b6042010d7cbe500210b050f5465c108be4ba5f638084d3965e6a9303906d3c345b4821f7ce407a56010faf542bfc080880f5cc9ace30442374388d108220828023151811004da5d80e808811bb150edd03aadf846fc22022c84a2e79640115ca726afe2608aeae57e31c8045a464d1f90d822cfff2de603c1165006e9edbc08b9dc35f502e03c49aa18840f823c24ba6018bc11dbdf36354e808f580bfeda1a047a0fdd9d107023c88025a8b6811f0978174d6808fe8dc89817003eb6ee5841ba024d975fafeaa8127b4de1aa6ea0940dc54430c304a473eafb85e025460b258de141077d659075c8098d698d976cb04cb5613f054382663b116c813c133f12e8a5ca409a531b3a8d8404d3424ab6772822ad07a936b1813bd558b5694209deaaa729ea204f43e9888324027a58f9ada00813e72b44575fa08db2986cb22c05139402a50f2828b6cf8e6789014504a882c8360a2f56fefb8e10517fe4cc8c8a828db3176936c01282e89a43d260a6b701d71dc7053990dbb815b829c9b3a960f6815006e0c91fc80a80e0fcde0a304c2bc36070f602ac6d3a4a5240157819a0c98660abd72b7ff0760567a48614175827bbf28a37aac16284ccc4aa1a0b18de21b9e15059731df6ca6402ce12305b267814c321ccffe920b76a0767f50f05bf73048afb382e2c16074db7c17286519e0d800ab446fc0ded205eda6e21949302f9d3a046d89817e18a6b3e9600bf959e46563e0590e44842e97830c8d54621b7c186a421d074b20c3ffadccdc800623c5355cfb502db0a6485b7f41922997073ca60c97cdc4ee4200651c9560d1b1032dd58454998017cccd62cad800cf43eef7a89d0683b2edb6d9903476f927dab981903b8fed25ee0d7258ebcb6f006c6107c0eea483694567f9f8f01a1a8fb02fc400dec41b67a73d06fdd24f7e15183854cc576b1041b11d9ae0c2ea0e6d8c76bcdd2074003674b19b03a3a7978d92ac1c06472f36e2c0ed265ff0101607709e3389e4903bf06c32700b81d0e1271c6a920f5287ef74cad07b5466ee1b7983b94887319bc81f9f1a9ae0a560ff918a151f210814cd2b50aca83f17f804fdc78214c20fe07a4e10cc1959edead0843bfc3b39c2044bb83a53cba022b3bfc750c02111fbdd4b8f9108e0534a74c9d8478a424995d50234dbbf422ba4124c0bf1295bd090c284ebedb404b40d8bea0998261cd283dbd6a12fb01a6b66d909dc44bfb1ce00501b33e87ecf8280497da168f214bfb3f1719f40a513f8250b4185581a0ef83b202b4cc07b8a51e15a56627b80230b2afac6daf81059afb4bb3a0b02e373f799bd3c175c06b584ff20c0f58b028c6d861d0342bf89983298ab1541eba19a801316b6a00d32423379fc006b0eca5b51e7c371036e97fb581bfafbf1faef30e767cd5797a98769573c7169b43d3dedba045821fdba5b1aaf7b1059891178589087812d46e33fc45a0908d30af8241e23576790d12d1da55e385589de7aec2d395c529793030265c2b3ea807a11be16be53b23e4390c0c60d4e2aa9466dd7b3069d6e37170afdeaa971dbd23c03dd2a9042a639cea1589000fc04b447e517f2ed3b9ade2f5ca8f163a989ce801665fb05d371e5d2e237b543f6f143b0c3e
theorem c45 : lev 0x1000031af0c2a2293 8 1201 (full 200 v44) (full 200 v44) v45=true:=by rw [← ShrincsGolfCandidate.Match.Cost.Folded.same]; decide +kernel
end A156.Tilt
end
section
set_option Elab.async false
namespace A156.Tilt
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
open Shp
def J : ℕ → Jn
 | 0=>⟨4,4051,0x10d26ab9f0123b98fa44d073bcb40c1d4,241307699204003,241307699204028,0xfffff24883811143,0x10000000005e131e3,0x10cfaed3efb14242e,0x149df65d7ca70384f⟩
 | 1=>⟨4,4254,0x1242b2da273d0fba564f6c2be0a8ea386,266615902723168,266615902723193,0xfffff0d83b42e991,0x100000000072d7ab8,0x10ec70764c7ba74b4,0x146420df4db3ab641⟩
 | 2=>⟨4,4572,0x13316bf706b0fa85f7ae71bd4c11ce2fe,283020877602373,283020877602398,0xffffefe98214d7f4,0x10000000008168ebf,0x10cbd474cf868da14,0x1409c55e762c616d8⟩
 | 4=>⟨5,5011,0x11d19074c576fa604f0bc6dc1b7196a73,258841345716458,258841345716483,0xfffff8a4aea26782,0x1000000000361f093,0x106772f03216bb383,0x13ddbbbf6e9a42a3b⟩
 | 5=>⟨5,5011,0x11d19074c576fa604f0bc6dc1b7196a73,258841345716458,258841345716483,0xfffff8a4aea26782,0x1000000000361f093,0x1072104a0a5b47d8c,0x13ea9696f2d3120fd⟩
 | _=>⟨5,5011,0x11d19074c576fa604f0bc6dc1b7196a73,258841345716458,258841345716483,0xfffff8a4aea26782,0x1000000000361f093,0x107b7fbf348ab3cc9,0x13f603d3063be657a⟩
end A156.Tilt
end


