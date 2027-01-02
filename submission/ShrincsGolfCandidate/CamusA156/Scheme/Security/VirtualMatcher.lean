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
theorem fee_s0_0 : fee 3 2870 1011686 0x10000000000000007daf640000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 3 2870 1011685 3802454 4085 2040 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_0)) _).trans ?_
 norm_num
theorem fee_s0_1 : fee 7 659 2870 0x100000000000000006a0690000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 7 659 2869 36384 3649 50 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_1)) _).trans ?_
 norm_num
theorem fee_s0_2 : fee 6 246 659 0x100000000000000000ec640000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 6 246 658 30265 3338 47 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_2)) _).trans ?_
 norm_num
theorem fee_s0_3 : fee 5 121 246 0x10000000000000000039310000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 5 121 245 32495 3132 48 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_3)) _).trans ?_
 norm_num
theorem fee_s0_4 : fee 4 70 121 0x10000000000000000013240000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 70 120 39612 3069 52 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_4)) _).trans ?_
 norm_num
theorem fee_s0_5 : fee 4 60 70 0x1000000000000000000e100000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 60 69 33496 2826 49 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_5)) _).trans ?_
 norm_num
theorem fee_s0_6 : fee 3 45 60 0x10000000000000000007e90000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 3 45 59 51416 3072 58 40 (checker _ _ _ _ _ _ _ MatchCheck.s0_6)) _).trans ?_
 norm_num
theorem fee_s0_z63 : fee 0 7 45 0x310000000000000000001:=by
 unfold fee
 rw [no_bits 7 45 (by decide)]
 norm_num
theorem fee_s1_0 : fee 3 3013 1114583 0x400000000000008a85990000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 3 3013 1114582 3845573 4086 2062 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_0)) _).trans ?_
 norm_num
theorem fee_s1_1 : fee 7 678 3013 0x400000000000000703a40000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 7 678 3012 38300 3642 51 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_1)) _).trans ?_
 norm_num
theorem fee_s1_2 : fee 6 252 678 0x4000000000000000f8100000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 6 252 677 31562 3330 48 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_2)) _).trans ?_
 norm_num
theorem fee_s1_3 : fee 5 124 252 0x40000000000000003c100000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 5 124 251 33645 3131 49 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_3)) _).trans ?_
 norm_num
theorem fee_s1_4 : fee 4 73 124 0x400000000000000014d10000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 73 123 41620 3074 53 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_4)) _).trans ?_
 norm_num
theorem fee_s1_5 : fee 3 50 73 0x400000000000000009c40000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 3 50 72 57464 3155 61 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_5)) _).trans ?_
 norm_num
theorem fee_s1_6 : fee 2 38 50 0x400000000000000005a40000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 2 38 49 84959 3341 74 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_6)) _).trans ?_
 norm_num
theorem fee_s1_7 : fee 4 54 38 0x40000000000000000b640000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 54 37 29741 2519 47 46 (checker _ _ _ _ _ _ _ MatchCheck.s1_7)) _).trans ?_
 norm_num
theorem fee_s1_z59 : fee 0 8 54 0x400000000000000000001:=by
 unfold fee
 rw [no_bits 8 54 (by decide)]
 norm_num
theorem fee_s1_z56 : fee 0 8 38 0x400000000000000000001:=by
 unfold fee
 rw [no_bits 8 38 (by decide)]
 norm_num
theorem fee_s2_0 : fee 3 3714 1698245 0x4000000000000d27a040000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 3 3714 1698244 4688816 4088 2494 50 (checker _ _ _ _ _ _ _ MatchCheck.s2_0)) _).trans ?_
 norm_num
theorem fee_s2_1 : fee 7 749 3714 0x2000000000000088f690000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 7 749 3713 42869 3676 53 51 (checker _ _ _ _ _ _ _ MatchCheck.s2_1)) _).trans ?_
 norm_num
theorem fee_s2_2 : fee 6 265 749 0x18000000000000112510000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 6 265 748 33635 3351 49 52 (checker _ _ _ _ _ _ _ MatchCheck.s2_2)) _).trans ?_
 norm_num
theorem fee_s2_3 : fee 5 129 265 0x20000000000000041010000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 5 129 264 35438 3140 50 51 (checker _ _ _ _ _ _ _ MatchCheck.s2_3)) _).trans ?_
 norm_num
theorem fee_s2_4 : fee 4 76 129 0x20000000000000016900000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 76 128 43564 3088 54 51 (checker _ _ _ _ _ _ _ MatchCheck.s2_4)) _).trans ?_
 norm_num
theorem fee_s2_5 : fee 3 52 76 0x2000000000000000a900000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 3 52 75 59771 3175 62 51 (checker _ _ _ _ _ _ _ MatchCheck.s2_5)) _).trans ?_
 norm_num
theorem fee_s2_6 : fee 4 60 52 0x2000000000000000e100000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 60 51 33470 2683 49 51 (checker _ _ _ _ _ _ _ MatchCheck.s2_6)) _).trans ?_
 norm_num
theorem fee_s2_z74 : fee 0 8 60 0x400000000000000000001:=by
 unfold fee
 rw [no_bits 8 60 (by decide)]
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
theorem fee_s4_0 : fee 3 2512 775120 0x800000000000000006049000000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 3 2512 775119 3203800 4084 1733 33 (checker _ _ _ _ _ _ _ MatchCheck.s4_0)) _).trans ?_
 norm_num
theorem fee_s4_1 : fee 7 617 2512 0x1000000000000000005cf110000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 7 617 2511 33443 3635 49 36 (checker _ _ _ _ _ _ _ MatchCheck.s4_1)) _).trans ?_
 norm_num
theorem fee_s4_2 : fee 8 465 617 0x10000000000000000034ca10000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 8 465 616 11103 3158 38 36 (checker _ _ _ _ _ _ _ MatchCheck.s4_2)) _).trans ?_
 norm_num
theorem fee_s4_3 : fee 4 111 465 0x100000000000000000030210000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 111 464 64270 3518 64 36 (checker _ _ _ _ _ _ _ MatchCheck.s4_3)) _).trans ?_
 norm_num
theorem fee_s4_4 : fee 4 67 111 0x100000000000000000011890000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 67 110 37683 3036 51 36 (checker _ _ _ _ _ _ _ MatchCheck.s4_4)) _).trans ?_
 norm_num
theorem fee_s4_z75 : fee 0 22 67 0x1e40000000000000000001:=by
 unfold fee
 rw [no_bits 22 67 (by decide)]
 norm_num
theorem fee_s4_z1085 : fee 0 22 465 0x1e40000000000000000001:=by
 unfold fee
 rw [no_bits 22 465 (by decide)]
 norm_num
theorem fee_s4_z157 : fee 0 22 111 0x1e40000000000000000001:=by
 unfold fee
 rw [no_bits 22 111 (by decide)]
 norm_num
def s0 : Shp := .tip 7
theorem s0_ok : Priced s0 0:=leaf 7
def s1 : Shp := .join 0 45 s0 s0
theorem s1_ok : Priced s1 0x310000000000000000001 :=
 join s0_ok s0_ok fee_s0_z63 rfl rfl (by decide) (by decide) (by decide)
def s2 : Shp := .join 3 60 s1 s1
theorem s2_ok : Priced s2 0x100000000000000000084b0000000000000000002 :=
 join s1_ok s1_ok fee_s0_6 rfl rfl (by decide) (by decide) (by decide)
def s3 : Shp := .join 4 70 s2 s2
theorem s3_ok : Priced s3 0x3000000000000000001ea60000000000000000004 :=
 join s2_ok s2_ok fee_s0_5 rfl rfl (by decide) (by decide) (by decide)
def s4 : Shp := .join 4 121 s3 s3
theorem s4_ok : Priced s4 0x70000000000000000050700000000000000000008 :=
 join s3_ok s3_ok fee_s0_4 rfl rfl (by decide) (by decide) (by decide)
def s5 : Shp := .join 5 246 s4 s4
theorem s5_ok : Priced s5 0xf00000000000000000da110000000000000000010 :=
 join s4_ok s4_ok fee_s0_3 rfl rfl (by decide) (by decide) (by decide)
def s6 : Shp := .join 6 659 s5 s5
theorem s6_ok : Priced s6 0x1f00000000000000002a0860000000000000000020 :=
 join s5_ok s5_ok fee_s0_2 rfl rfl (by decide) (by decide) (by decide)
def s7 : Shp := .join 7 2870 s6 s6
theorem s7_ok : Priced s7 0x3f0000000000000000be1750000000000000000040 :=
 join s6_ok s6_ok fee_s0_1 rfl rfl (by decide) (by decide) (by decide)
def s8 : Shp := .join 3 1011686 s7 s7
theorem s8_ok : Priced s8 0x7f00000000000000095724e0000000000000000080 :=
 join s7_ok s7_ok fee_s0_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_0 : shape (Frozen.htShape 0)=s8:=by rfl
theorem price_0 : Priced (shape (Frozen.htShape 0)) 0x7f00000000000000095724e0000000000000000080:=by
 rw [exact_0]
 exact s8_ok
theorem ideal_0 : fail (Frozen.htShape 0) ≤ 1/2^33 :=
 bound price_0 (by norm_num)
def s68 : Shp := .tip 8
theorem s68_ok : Priced s68 0:=leaf 8
def s9 : Shp := .join 0 54 s68 s68
theorem s9_ok : Priced s9 0x400000000000000000001 :=
 join s68_ok s68_ok fee_s1_z59 rfl rfl (by decide) (by decide) (by decide)
def s10 : Shp := .join 4 38 s9 s9
theorem s10_ok : Priced s10 0x40000000000000000be40000000000000000002 :=
 join s9_ok s9_ok fee_s1_7 rfl rfl (by decide) (by decide) (by decide)
def s11 : Shp := .join 2 50 s10 s10
theorem s11_ok : Priced s11 0xc0000000000000001d6c0000000000000000004 :=
 join s10_ok s10_ok fee_s1_6 rfl rfl (by decide) (by decide) (by decide)
def s12 : Shp := .join 3 73 s11 s11
theorem s12_ok : Priced s12 0x1c000000000000000449c0000000000000000008 :=
 join s11_ok s11_ok fee_s1_5 rfl rfl (by decide) (by decide) (by decide)
def s13 : Shp := .join 4 124 s12 s12
theorem s13_ok : Priced s13 0x3c0000000000000009e090000000000000000010 :=
 join s12_ok s12_ok fee_s1_4 rfl rfl (by decide) (by decide) (by decide)
def s14 : Shp := .join 5 252 s13 s13
theorem s14_ok : Priced s14 0x7c00000000000000178220000000000000000020 :=
 join s13_ok s13_ok fee_s1_3 rfl rfl (by decide) (by decide) (by decide)
def s15 : Shp := .join 6 678 s14 s14
theorem s15_ok : Priced s15 0xfc000000000000003e8540000000000000000040 :=
 join s14_ok s14_ok fee_s1_2 rfl rfl (by decide) (by decide) (by decide)
def s16 : Shp := .join 7 3013 s15 s15
theorem s16_ok : Priced s16 0x1fc00000000000000ed44c0000000000000000080 :=
 join s15_ok s15_ok fee_s1_1 rfl rfl (by decide) (by decide) (by decide)
def s17 : Shp := .join 0 38 s68 s68
theorem s17_ok : Priced s17 0x400000000000000000001 :=
 join s68_ok s68_ok fee_s1_z56 rfl rfl (by decide) (by decide) (by decide)
def s18 : Shp := .join 2 50 s17 s17
theorem s18_ok : Priced s18 0x400000000000000006240000000000000000002 :=
 join s17_ok s17_ok fee_s1_6 rfl rfl (by decide) (by decide) (by decide)
def s19 : Shp := .join 3 73 s18 s18
theorem s19_ok : Priced s19 0xc000000000000000160c0000000000000000004 :=
 join s18_ok s18_ok fee_s1_5 rfl rfl (by decide) (by decide) (by decide)
def s20 : Shp := .join 4 124 s19 s19
theorem s20_ok : Priced s20 0x1c00000000000000040e90000000000000000008 :=
 join s19_ok s19_ok fee_s1_4 rfl rfl (by decide) (by decide) (by decide)
def s21 : Shp := .join 5 252 s13 s20
theorem s21_ok : Priced s21 0x5c0000000000000011b020000000000000000018 :=
 join s13_ok s20_ok fee_s1_3 rfl rfl (by decide) (by decide) (by decide)
def s22 : Shp := .join 6 678 s14 s21
theorem s22_ok : Priced s22 0xdc0000000000000038b340000000000000000038 :=
 join s14_ok s21_ok fee_s1_2 rfl rfl (by decide) (by decide) (by decide)
def s23 : Shp := .join 7 3013 s15 s22
theorem s23_ok : Priced s23 0x1dc00000000000000e772c0000000000000000078 :=
 join s15_ok s22_ok fee_s1_1 rfl rfl (by decide) (by decide) (by decide)
def s24 : Shp := .join 3 1114583 s16 s23
theorem s24_ok : Priced s24 0x3dc0000000000000a7d11100000000000000000f8 :=
 join s16_ok s23_ok fee_s1_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_1 : shape (Frozen.htShape 1)=s24:=by rfl
theorem price_1 : Priced (shape (Frozen.htShape 1)) 0x3dc0000000000000a7d11100000000000000000f8:=by
 rw [exact_1]
 exact s24_ok
theorem ideal_1 : fail (Frozen.htShape 1) ≤ 1/2^38 :=
 bound price_1 (by norm_num)
def s25 : Shp := .join 0 60 s68 s68
theorem s25_ok : Priced s25 0x400000000000000000001 :=
 join s68_ok s68_ok fee_s2_z74 rfl rfl (by decide) (by decide) (by decide)
def s26 : Shp := .join 4 52 s25 s25
theorem s26_ok : Priced s26 0x2000000000000000e900000000000000000002 :=
 join s25_ok s25_ok fee_s2_6 rfl rfl (by decide) (by decide) (by decide)
def s27 : Shp := .join 3 76 s26 s26
theorem s27_ok : Priced s27 0x60000000000000027b00000000000000000004 :=
 join s26_ok s26_ok fee_s2_5 rfl rfl (by decide) (by decide) (by decide)
def s28 : Shp := .join 4 129 s27 s27
theorem s28_ok : Priced s28 0xe0000000000000065f00000000000000000008 :=
 join s27_ok s27_ok fee_s2_4 rfl rfl (by decide) (by decide) (by decide)
def s29 : Shp := .join 5 265 s28 s28
theorem s29_ok : Priced s29 0x1e000000000000010ce10000000000000000010 :=
 join s28_ok s28_ok fee_s2_3 rfl rfl (by decide) (by decide) (by decide)
def s30 : Shp := .join 6 749 s29 s29
theorem s30_ok : Priced s30 0x3d800000000000032c130000000000000000020 :=
 join s29_ok s29_ok fee_s2_2 rfl rfl (by decide) (by decide) (by decide)
def s31 : Shp := .join 7 3714 s30 s30
theorem s31_ok : Priced s31 0x7d0000000000000ee78f0000000000000000040 :=
 join s30_ok s30_ok fee_s2_1 rfl rfl (by decide) (by decide) (by decide)
def s32 : Shp := .join 3 1698245 s31 s31
theorem s32_ok : Priced s32 0xfe000000000000f049220000000000000000080 :=
 join s31_ok s31_ok fee_s2_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_2 : shape (Frozen.htShape 2)=s32:=by rfl
theorem price_2 : Priced (shape (Frozen.htShape 2)) 0xfe000000000000f049220000000000000000080:=by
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
def s52 : Shp := .tip 22
theorem s52_ok : Priced s52 0:=leaf 22
def s53 : Shp := .join 0 465 s52 s52
theorem s53_ok : Priced s53 0x1e40000000000000000001 :=
 join s52_ok s52_ok fee_s4_z1085 rfl rfl (by decide) (by decide) (by decide)
def s54 : Shp := .join 8 617 s53 s53
theorem s54_ok : Priced s54 0x100000000000000000350690000000000000000002 :=
 join s53_ok s53_ok fee_s4_2 rfl rfl (by decide) (by decide) (by decide)
def s55 : Shp := .join 7 2512 s54 s54
theorem s55_ok : Priced s55 0x300000000000000000c6fe30000000000000000004 :=
 join s54_ok s54_ok fee_s4_1 rfl rfl (by decide) (by decide) (by decide)
def s56 : Shp := .join 3 775120 s55 s55
theorem s56_ok : Priced s56 0xe00000000000000007928c60000000000000000008 :=
 join s55_ok s55_ok fee_s4_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_4 : shape (Frozen.ownerShape 4)=s56:=by rfl
theorem price_4 : Priced (shape (Frozen.ownerShape 4)) 0xe00000000000000007928c60000000000000000008:=by
 rw [exact_4]
 exact s56_ok
theorem ideal_4 : fail (Frozen.ownerShape 4) ≤ 1/2^32 :=
 bound price_4 (by norm_num)
def s57 : Shp := .join 0 111 s52 s52
theorem s57_ok : Priced s57 0x1e40000000000000000001 :=
 join s52_ok s52_ok fee_s4_z157 rfl rfl (by decide) (by decide) (by decide)
def s58 : Shp := .join 4 465 s57 s57
theorem s58_ok : Priced s58 0x100000000000000000033e90000000000000000002 :=
 join s57_ok s57_ok fee_s4_3 rfl rfl (by decide) (by decide) (by decide)
def s59 : Shp := .join 8 617 s58 s58
theorem s59_ok : Priced s59 0x3000000000000000003b4730000000000000000004 :=
 join s58_ok s58_ok fee_s4_2 rfl rfl (by decide) (by decide) (by decide)
def s60 : Shp := .join 7 2512 s59 s59
theorem s60_ok : Priced s60 0x700000000000000000d37f70000000000000000008 :=
 join s59_ok s59_ok fee_s4_1 rfl rfl (by decide) (by decide) (by decide)
def s61 : Shp := .join 3 775120 s60 s60
theorem s61_ok : Priced s61 0x1600000000000000007ab8ee0000000000000000010 :=
 join s60_ok s60_ok fee_s4_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_5 : shape (Frozen.ownerShape 5)=s61:=by rfl
theorem price_5 : Priced (shape (Frozen.ownerShape 5)) 0x1600000000000000007ab8ee0000000000000000010:=by
 rw [exact_5]
 exact s61_ok
theorem ideal_5 : fail (Frozen.ownerShape 5) ≤ 1/2^31 :=
 bound price_5 (by norm_num)
def s62 : Shp := .join 0 67 s52 s52
theorem s62_ok : Priced s62 0x1e40000000000000000001 :=
 join s52_ok s52_ok fee_s4_z75 rfl rfl (by decide) (by decide) (by decide)
def s63 : Shp := .join 4 111 s62 s62
theorem s63_ok : Priced s63 0x100000000000000000015510000000000000000002 :=
 join s62_ok s62_ok fee_s4_4 rfl rfl (by decide) (by decide) (by decide)
def s64 : Shp := .join 4 465 s63 s63
theorem s64_ok : Priced s64 0x30000000000000000005ac30000000000000000004 :=
 join s63_ok s63_ok fee_s4_3 rfl rfl (by decide) (by decide) (by decide)
def s65 : Shp := .join 8 617 s64 s64
theorem s65_ok : Priced s65 0x700000000000000000402270000000000000000008 :=
 join s64_ok s64_ok fee_s4_2 rfl rfl (by decide) (by decide) (by decide)
def s66 : Shp := .join 7 2512 s65 s65
theorem s66_ok : Priced s66 0xf00000000000000000dd35f0000000000000000010 :=
 join s65_ok s65_ok fee_s4_1 rfl rfl (by decide) (by decide) (by decide)
def s67 : Shp := .join 3 775120 s66 s66
theorem s67_ok : Priced s67 0x2600000000000000007befbe0000000000000000020 :=
 join s66_ok s66_ok fee_s4_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_6 : shape (Frozen.ownerShape 6)=s67:=by rfl
theorem price_6 : Priced (shape (Frozen.ownerShape 6)) 0x2600000000000000007befbe0000000000000000020:=by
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
theorem excess_0 : excess (shape (Frozen.htShape 0))=0x255c9380000000000000000003e10a150d23a00:=by
 rw [exact_0]
 decide +kernel
theorem joint_0 (A : Scan (project 120) residue) :
  pr (fun o : Shp.Orc Node Answer (shape (Frozen.htShape 0)) => ¬ Ready A (shape (Frozen.htShape 0)) o) ≤ 1/2^33 :=
 ready_dyadic A price_0 excess_0 (by norm_num)
theorem excess_1 : excess (shape (Frozen.htShape 1))=0x29f44440000000000000000004b5b52c5232100:=by
 rw [exact_1]
 decide +kernel
theorem joint_1 (A : Scan (project 120) residue) :
  pr (fun o : Shp.Orc Node Answer (shape (Frozen.htShape 1)) => ¬ Ready A (shape (Frozen.htShape 1)) o) ≤ 1/2^38 :=
 ready_dyadic A price_1 excess_1 (by norm_num)
theorem excess_2 : excess (shape (Frozen.htShape 2))=0x3c12488000000000000000000ada4719238be00:=by
 rw [exact_2]
 decide +kernel
theorem joint_2 (A : Scan (project 120) residue) :
  pr (fun o : Shp.Orc Node Answer (shape (Frozen.htShape 2)) => ¬ Ready A (shape (Frozen.htShape 2)) o) ≤ 1/2^44 :=
 ready_dyadic A price_2 excess_2 (by norm_num)
theorem excess_4 : excess (shape (Frozen.ownerShape 4))=0x1e4a31800000000000000000024a5dc128bc600:=by
 rw [exact_4]
 decide +kernel
theorem joint_4 (A : Scan (project 120) residue) :
  pr (fun o : Shp.Orc Node Answer (shape (Frozen.ownerShape 4)) => ¬ Ready A (shape (Frozen.ownerShape 4)) o) ≤ 1/2^32 :=
 ready_dyadic A price_4 excess_4 (by norm_num)
theorem excess_5 : excess (shape (Frozen.ownerShape 5))=0x1eae3b800000000000000000024a62492464e00:=by
 rw [exact_5]
 decide +kernel
theorem joint_5 (A : Scan (project 120) residue) :
  pr (fun o : Shp.Orc Node Answer (shape (Frozen.ownerShape 5)) => ¬ Ready A (shape (Frozen.ownerShape 5)) o) ≤ 1/2^31 :=
 ready_dyadic A price_5 excess_5 (by norm_num)
theorem excess_6 : excess (shape (Frozen.ownerShape 6))=0x1efbef800000000000000000024a638032c5e00:=by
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
def v43:List ℕ:=dS4 0x10000635e2200e65e 46 0x3fffffffffff 432 0x31b0aad117e50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c284b13bc40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c25e1e1f740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c2378b0a9800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c210f7fd400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b07a993dd8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c1c3d1f900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c19d3f0218000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c176ac12b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b054064ab10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c129864a500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c102f371600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c0dc609fec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b02d73757c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c08f3b136c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c068a8587000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c04215a4ec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b006e0be39000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bff4f05454000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bfce5db748000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bfa7cb21b400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031afe04e24e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bf5aa60d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bf34138de40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bf0d811640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031afb9bba98700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bec05c3d7800000000000000000000000000000000000000000000000000000000000000000000000000000000c6be99c9dc4800000000000000000000000000000000000000000000000000000000000000000000000000000000c6be733782980000000000000000000000000000000000000000000000000000000000000000000031af93294c1a000000000000000000000000000000000000000000000000000000000000000000000c6be2612e5ac000000000000000000000000000000000000000000000000000000000c6bdff80a274000000000000000000000000000000000000000000000000000000000c6bdd8ee66b000000000000000000000000000000000000000000000031af6c970c9d0000000000000000000000000000000000000000000000c6bd8bca05ac0000000000000000000000000000000000c6bd6537e0600000000000000000000000000000000000c6bd3ea5c294000000000000000000000031af4604eb1100000000000000000000000c6bcf1819d6c00000000000c6bccaef961800000000000c6bca45d963f1af1f72e777
theorem c43 : lev 0x1000031af0c2a2293 0 22 t0 t0 v43=true:=by rw [← ShrincsGolfCandidate.Match.Cost.Folded.same]; decide +kernel
def v44:List ℕ:=dS4 0x1000b17f0b70ae899 51 0x7ffffffffffff 505 0x68bb2b4d3de30d293e57d247a1a54147094e1c347f0fb038b48687e45f37a350c5a25589a08211623ad138598229647f18820044fe490301a80899693e8c21811211d48be8582230d467de1604451720bb6430883b6de0c1c21101b4c4fedd822081aeb78e88448883927fe307cb2ae0c5ec8118ec456a067422d2e0aecc7f045446288063808a2e78b02ba0113369767b4a822a3d342fbd284686d226d10c08f1c414e53901222dc79602fc24a25a7645cd0499c17a0553d087dbee510e0c12a7ae16fae40252aa54e8c4184a42579cad3a093b154a8a202126039350e3fc24a6c4de3a6f048e3ce2798db09168401c0c36121d4f5db6908241180a3621e8482a5625385f08146cb3c0bb812282f026fd64243c5010b3848482f4c186d6f0911d602398ae126a68456927424d3261134d7849337fd4d9450916ad2ea03101236e8b86174024d52c2fa7f704b099cd93d3408b8c00befa341369f52e3e45c271b9f2bb7da04e463314507209cedea243638138aee6b14a3827017476d4a784da87bb8e61d09aa9af493c6613436ac828cc422c5db30cceb04d66bd0a0d78099bba804fd0c1331417090b6c262ae58d803484c47e5f30fda097fa63aa2d4a12fe0e22e583825e56e70037f04d0f979bae0c09b40f4f89df811a72e9d959b426c26409dca384d4e4f576e6b09c5852a3bb9c13e46cc1e6374285de1f010d4051a1403b09560a451e8778494149c8cfdb31d42935cab4871184b33a8c07e120a5d38310560a14a317afb7c1028ff43bcd4da051b7010a101c0a25df1703b7614437c48e5a44284ebe85ea8b0508aef22daa108f49a06053141456929c23e1c2887c071afb6050cfd695c9bd0a454474cf8a2149cde2c8d8a42902b28b3da20522e50c84a970a759d42347b013512aa89dc382b8b84def0cb857b4f607c7780af82dbcdcdbe0af9a97b785e015f2ca554fba82bcc5f0ca6560576029a3113a0ae3e365c520415c0adf3c32e82b74cdf20a4f056a43bdffda20acc2150853881587704f24c602af825b93c24043de0c3b647a0ae26bdf5238415af645784c682b371b51a1fb05621b00254200ac4b39561fd0157bd91a4e3a02adbe24aa92c055855afdd5100aaad630d5090155161b607f982aa8b6c99ac80552fd0c45da60aa23c3b689c4153e21ec6c2882a7dcfd30df105648d0990516091683d025d14160ac113670782bd69a55a1ab0574046c418b20ae408e262dd015eba4d831b182c452c31ddd30594c582637f20b400a6a2527c16a8407fedee82d9318e3fc1b05badb16e83720b847523a155c1715db61596a82e39c188980305c797ce9ed54099f3e7345cc41762e446ea9202ec0a66ba84f05d3ac1fa30fc0b9d6f92318e4172706bcf78402e267c709a2105bffc038b99c0b769661ef44016ea30863bc882db2c6cb41d205b268c692bd20b5da90792e5c16ae207c04b402d449823c16e04556d6ee16c20b83c650a2b7416f80a26478e82dccfa99672505b5d196d31f60b64eee33055c16be6ab527a902d68ac9b44fa05aad769c66260b57681dc508416fbaf6d040502e705bb984f505ccdb1da2c8c0b9c53b67746c17634259853182f327f21b33404df088b68fc40c2d5f74da6241882af54011083134147bcb25062aa733fa95a0c5a0d571a99818b75a5e74a9831699424facb062b6b04300ea0c514ec080bac189496994cb4831138de061ef061f815f37ba60c363d0bc6298142ee25ec05b0315086146b1e06237d2aa45800c3afd60da860185ffdbb3251830989468b2ec060e9e71723060c154a162767c181d7283a0ad030319775ff0d06038bc0bb3cc0c027a94ff14017fd6624052f82711858e6c9106169f8dfe4c40c25a811e7f20183ecb26113f030b1c523fff90628a4456de580c6430348fa3c18beeb97e757831c6d4f32aad0647e41c923180cade6401a6a41993bda76b7e83380df09e5e40678ff02edb700ad067fc4dd841a78349cc3bc034eb5b07c62f069b50564f5f00d303589600e81a4fee8f20328347a8859e267068a41bce86ce0d0a35448aa5019ffbe3cdc56033d7cc1a32e506763a868b74a0a8852f503b301a2c721ba32c8342176dac393067e0ddc1a09c0cf1809fa7e9c19d08313597a83381b5cb8319066cde34c428e0cd4403b4a734199f693aab9703330bb2ab2f10664b7162b2680abd0ab5e5bb819ff0dbba8f5834d9c1480ef906bc679b813180d92f57c138f01b59214c95c60370f139e1adb06eb7bac3c78e0de586d9693901bde1622fc57837cfa64c9b1505d8c6c4b37000e2d7ea69f2201c415100dc950384bce64f6a707025da382db00df6a50997dd81bd1c1b6e8098376f9da7bf9b06e7dddeabc2a0dc4b0ef858c81b7550b6fe9882acd3cea4b7a06fe099bb91720deb4b57104f01bb9d47dcb3b0374379f9e21e06e3593481bd00dbe6536628a01b6f19d19734836c8dace1d9106d700a234fe20dab0570b9a7417e78896defb039dedc93f1980749600dc84120ead45f36c9f01d89c423255103b5e8c35881d07726d958b9840eec33a33a5401ddca3562ea10328c9e6c63c3079413fa9a1f20f16a13ebcb901e09a4c0958083bdc62f22f110773c5c119dd40ed7c63e93f781d9238b2cee303aef9e2fa3a6075801298571c0bb53a1d1c1fc1de72d72c11a03b813161c3500769446dfa3100ec941192f5981d7cc1ed540983ad5cfbd2c67075737efb775e0eaf5070720881da3cadaab62834054203706807f6d6dc95d5c1001dbec1ff0c201a709e34b88404d684cc3400809d6589322c100ed722867a4200c22fbb4ae040092c29996406c87fc966fa2102f3667f8df02029f625f7c103ff24e43e33b07f4170454bc80fdd03d0d6ef81f978cab987d03ef313c0b1c60668282760962100102d5904181fe7766e6c7283f8bd635e62a07e9e10696dca0fc7295e29fa41f7a9480163683f5efb289fd506f4ecd57c78e10f10f46628d0224536dc473b044d39b7aa67d08a17022d06be11429b8ed3a742277b5edd608044cb8bf8dcc5077432d3fd19811699c515e8dc2294bbaa81ef844c4990d37620890cf6d1111e110991399327021e7f82b5cbb043a5c3ac2e6306f090cdb9274113a8946bd4b0223d5a43ea820445fcfc29cd50882e4567fc421104c560503582286adc3996f04637a77b749c07e5538052a2012b556d8bc5f82585984f429804ad083a3031509532c993e784129b4f3b1fc8c21009de0397984ad4ce26fb0a094cfa9b101461275200eedb8c24bf1868568a0493088610f5e09193373f021c0fa61e62a23b424f97e970af6049837fdf9b10092c9f916837e1243da127b75824c3a4429714842a590248bb409a83ebc3288c13e97bcb5bb2428376abf62940508918b244ee0a09258aa2b781403b2398abb02442e488c89785071773eaf060a01527a25a6213dade3d92948279c5ee2682684eb4390d1949089ee4ee6988413f15df705f1c27c79a2e554504f20b4abe44409fbddcc65f8012b77ca0d891829e4c590bcff0548aa19853290add5369f086a15d78133cba5428453f2f5cc9857a7ab63aacd0ae075d32cf4a159caeb5200402aea5aeeead284e07faf7e29f0acae05135cb2157ca8df7a26c2ac85b7ecd368553c09d03d4209db81e95b3c615ff5a583b9442ccfd85aec3105b0def004bf70b9e4a552ca86160bd451a1e0c2fb6c414c47785eb0411a77360bc0e3f6334a21763fe722a8642b79d39265c285da3cf794b660ba7748e6f1f4173a7ea6acc802b758b3db7e505f7974e28f590c2ea0170b27a18c4e4182d24c2fbd883f6eba066bc36de73c40cf69ad56945819b623d37d37030dbb317d1ff8665b7608013e0cb5da5a9344a194d39beb03c830026539774a065f2d6ac879c0cfa9ee10b7181a91aa4936ea83425d0c6c5cd86e3615afa00b0e16d04f2768e1b127df775a9038577a7b97e506fd2d4e7ca3d0de60e5f07db81abe1a96d895437dfe72f65838723f0d233e850e18598aa10b01df8b6f0e6ea03c6a03a5c7d9877a6517288a10f8be26b6f4ac1ec9cda089db43bedeeb38a8587a4a06cff9ae0efaf787ce4461f9f9eccad85840d9c6719b0f0800cea37b21c10bbc4d9b815c22238e57f6218430c714b1c82887dac52099a510a28b30e86e822d6e115ada4847aa1675e1a408fdd6ab84e98127a653db474a24e00f5bd40544be23e1066000956630389d691316e7697568027367fe31acd45131b698740f8a3476103a37d14c51ce29794429e3ce310962c55be1dcc9be30b0dff1b138d716d168a5fd52c2df6a3d89f7d05c7a7d7637808bfa2aeda559118af64214c7243377a00df83c86840bdf63a488d331b95f60751c0213cda09fe3a6a42b50e10c76f2bb66f6168f245c46373a02088d5dbef4844416c6e6a6a188c43c4e02a4d12f3b6556de3c27f7492cff00a5547d08819f40ba021757663a99ca578c40ab839b2ecef7a488879e3335035e957465cd2764f4b0331fca2efb
theorem c44 : lev 0x1000031af0c2a2293 8 465 (full 200 v43) (full 200 v43) v44=true:=by rw [← ShrincsGolfCandidate.Match.Cost.Folded.same]; decide +kernel
def v45:List ℕ:=dS4 0x10044dd70fcaa602a 53 0x1fffffffffffff 813 0xe4619e94931c073302f2b42e203976c2e864aa41cf3d4c653dfa0e92692232eca07457f0afc95783aa598915b9f41d9706a3585a60eb50fcf7bbda06d1208fb9f06037248f9ed851c1b678d36b4ca40dc4838c7330506eb9616a8ba103748fa4cfa2dc1bea1cf44bdc60e0a528557936070037ea18c038384c6c61ac8d41c53510ebdcd80e1a9d6f83a8a072569c5b06a4838f99a1283d5c1c74545c30ad60e62b9003c6390726fde86228f838e9c8e0f40041a4eb15f143400d0c6868239a506907c581f0db034689667af09019f1f3730d5440d243ab7565d80686827cb5a5f834aa91b9b873c1a445ac2ba53a0d327af683d2f06ae8f8d5bfff8353e7f8a3e9701ab54e574ae940d7e20a830d6906b99253026ec0363b2efcdbcf81b370e0fc468e0d6f14640f79c06dcd5a32afbb836a6527166bdc18b706d61ccfc0c730933e0027062d563dc2f9a83216779c8b19c18d5544c5596e0c8d6b618747a064b96dab536d8323dcd6541f0419a22e7e811240cc33367e357b067c8d2d9e2df833964161dc21819fb99f17cddc0d1068523e6ef0682f1cd5044e8344c399c599a81a40bd25c01c80d3c15924bd30069da5b307f6e834d1fc0af1cd41a821b76d2fba0d21863b2f264069f52162a47e82ef0619eeb54c1768aec23d7e40bdfb57154f3705f0a59efecae02fda39003245017c8f1ad6c0160c0220379c89005f2686870865030621b3363e2417f84056ffcf80c1f6eb47cf8505f668812255e830a3517b8e6bc1852deca58a8a0c31833feb1a606239aa7b9efa030c9b1d15e0e8189ec7e910a700c30bc3a38296062bf98fc9c3f8309144ac03c2818d2540e76d120c71099ee28ad063dad2250b378326b2337f780c15f4e23a3fc900b211cd9478ce0587609e562d202c60976030f2016661c4b63ffc0b5e01938424105a5c2dee2e4b02dd9ea6aba28016c3e750a6c000b8d8e9fd9feb05b8ef36da0de82e4a25644997416df70e898f820b77b26070a9a05c2b2472a1a282ee4d335b7060173385da472be0bcfe6853279c05d76fe8d9dd482f7899b2d43fc177dbad447e180be13fb17e2f405cfdb00ccd2782fd820ff6b01817c11cbe8ac460bfd8d6bda1b405f6894e9d7ce83008be2294b08147212ac68ef00a45473ba6a800515030421d440288480bdee5841469179968f900a67aa59f523805259baaac4c3829ca51fc98d7814c1d7e6a08260a79975fbafad053db31820579829fb651493b70152319a7606c60a5d169fb7e2705595250b63c502a82ee156293c1589814e894220aaba6813e072056c4e28905ee02ad719b65ac0415c43bc5e47e40ac00346b12a6055ed5cd441cd02b952764aff501620554594f300b087162e2bf9059c8e30c8b4e02db0179219040170673dd5a69a0ba020f67242a05c8669d3729c02dcf4ebc741dc17288d59caaa00bb2e8c2bee8104d37ef2772e30270f2950f6ebc1344ed0e848fa09c15a8146a4c04e41b552b1a0026e9fc6d44144135eaa6b6032e096c4cc381cdc04d898091a783826cdaa5c45f8413667561e467a09bd7d6e9310b04e1c3815d00b02713c6088ebcc139b9a399e23609d4b1f92cd1104ce82ccb462b8278108699791413c5da8db9aea09e6bc33a29be04f4f2bcd5f62027df0e6b2789c13f38acf566b609fb8c178800d0501407c95b210281350f71935c1386c0104833a0a0c16dfdbdae050bc035888258287ed43dd7f90144c6d9e79f780a2d967ed81cf051ee103ecd2282920cb2a454e414a2837796ace0a183c5bd70f3053af17e300d4029f7289883e78150f82014cc5e0a94b1ef06cec0441c1b8a73360221b439dcc03c112b80e7ebff20893b9b5d5ab8042aa367437b302283eed55e958114d80cb9b1fc08a915b88c4ce04578c4382d8b022e1b67a23cbc11782cdd8ab3e08c92f3d5410604649de6da11602361fb2d605a011aa9e00dd50e089e3d7fadcd504752da016793023d8ccfcfb3f811de81315c00808f615ef020a6047a900aa2ec48240427aa4411411fe2d1fa720809090f13ea296047fc9caf9e34822c0ed0c912401202c87443be00908999c397770481c1e2089ef824479a22e4754121e5f289ce7c09205dc427591048f6a5a9badc824b3b5e29fdc811b4f5097cfc80943cbe0cb84304a2df3b371580252816cecf4fc12972cbe66188094b55110277a04ae828286cb38257afef18c41812e13517944f609167c9efac0104c5e45b40d7d8262f3afe49274130e518a89e200992c6d0cfe8e04ca332fe33e9026963ba62b7640e81dc476996a074bfa1995a6e03ab32bb1e2c481be7c6e1ea2640edcef4f97e120772be412d6c303be6ee038ba081e0b7a49c296c0f0c6cbc859da07894ab78a61603c70c24aff4501e51d5bf5a6f40f2b829ad6a12079a1dc8203f003a011ba1ca1301ed273eebe2600f6868512890607aefd41fd6d603d5a2110b0fe81ebf518d9f4000f65b628172ba07b349bf7b22f03da6c0f7b3c801ef7d1505c8380f878400b9cc00764532fd3f6b03e9f1824e90f81f724528eb2280fbcbc9731dd607ddd2b4ea33703ef9ff32ee8d01fa510881f6f00fd1a28f7f44c07e5d6bfe64e203f47c4cc2efc81dff0398fdd380ffde68e1b79a07f9aa06edca203fec51cff82101fdff6db3b3640fea50962e9ae07fde0afa9d510400a2fae55bf8200a0f5393ea41017bc6ed65480814bc9f008f103d4178a3211c020bde4d6457dc10712b400433608397290ecabf042005aaeda000212cc05d4c6f0109a4d8d2c3c60851b7c9c02c1042d8c4a8830e81fd58b1b6893010f9fa9d63636088628a90d5c70441a4e054323822269805e08e41119d4b0b0758088e13d3fbe28044f8f210094082290089a59e14106bfb2ffeefe08ce8e815ac81046798747983001799f35bcb1d80bd32fb0f3da005ecb3c2299a102f7cf2dddab0017ca00ad3b8a40bea75c3979a605f7f87b2f76902fd4552e2026817f48b33c95340afa73583bcd2060c9a86bb67c0305a177521c4018305706c55480c1900a882172060b00088f49103052a9bbc32981829b837245780c16f054563f4060d276f718440307c45693ef801848edf5382100b2df088b2cbe06263a899eae30313db7041728818a57c5621b780c56975431ddc062d4128aa4ec0317b036b871f018c5e7525a1140c676318e4a8c0635defb1c0b1031c136d3cd39018e9916ab42840b6f9484b83c8064d5b8010d06032564104476c019263baa407f00c9483fa91d9c06494931d83c903245e29645d401924059ebb4cc0c94e849d89d0064cf7f7ba1e2032859638f064816e46e7e2012c0cda925b2bb920670b8d8085e3033a869659000019e79c53119fc0cfe8ae174cb80684dd5f5f97d0345602695be381a42be46938c00d2d8f35969c2069cd03485ce5035175f39808c0184daf0db02400d81b25fd6cac06c276b4aba9c03603ab062c3f01afd3b531c4c80d82e2270f4b206c47c43b626303645253671f081b36761140e440da6aa9c37c08064ba0257188c037899e434c1001bd2aabfd2b000df0eeba695d606fc54b56f1cf038020cd9fa8b01c1056e57528c0e1321277c044070e33c0d2eff0388d979f950d81a08506f6247c0e56ba5783188072bbb762b3e90394c96805e5101c8ad52bf9a780e3bd97d869c0071cd440070cd038e8cb8c978f01c7bef82b6aa80e4407dd2420c068cdbe5f954003a1b13844f7e01d145705e09300e8f016bd996e074a35790313403a69f4fd8a6581d41fc7e810fc0ea7ebb920d6a07574d182bc9b03545914c7af381def8a016a5e80ef6193b616a4077aff217e5b703bc0725a6e5600eded5718fad80773ef4185c0203b8fabd433c501dbfe23e9d7900ef4b8fcf7700076e21aec977003c1b951f396901dde129807e580f0a6fa3d5ccc05eb6078e5b5c03d284880dd9901ebbd94f63dd80f44f2e8c8f5807b80d853587a03d65a89376d201ee133876cd080f735b43d0b6407b8171e34e9a03e35b757b19901eeb49940dae00fa3410d40be407ca3d1c55a2603e8cd5c13d8601f633c0e5dd380fa50e5e8c71007e68abd4da7c03414e36ac0500201919f59cb401008f36904bcc080148458517a0406478b6a94d01ff7f557979a0101b871e58bb80804c39c9c1a804025a62db62e020318938b15c80ffd5973232f4081191779d1dc040398fd88fc10202b15d0d78b01027c1493f12c080b0d79ba22a03537dc82cebb020e6a6c4b9c58107e44d0100ac08450ee66aa7a041cf5c19c7d60213e58de736d8108c280f3f07c084b5ebcdefe004296fa3019ea0211c1fa66234810bcaad6610d80855789d8e8cc042c1aa0108f802189f3f1764c810ae40b1c6588086a1893568c0036db0dba196702210ad4af5058111e9908d706c08826db0f6b360445ece298122022254fe75d10810f832bdefabc088a22cd65e36043d3b8753e07021dbf766b397810f3f5b855c70086c32fcbf7a6043df1d0c6e29021e50ac95136010e64753ce29c088572961605e036ff81900c000229995d7aab5011599c4b14cd808a15093e7d340457891677faa022b647eacc5c811493f23a732408b8afba6cff604587878d11ff022c256c896d00117b9f7010e9808b59eabfa356045eb5452169c023102a5172248117625ce63630070eb147672b80478ef73c2eff02391cee2dc33811eeb586816fc08eec5ca66c720473be2c6e2b2023d710773f66811d7627af91ac08e7c97664e3c04771c00db42402392b400c645011cad1d96275808f2a92f8b16003ac655ba25a40247f0648963d0125023f64d9080922ba9609bcc0496fb92570ef024da4b4ff18301265da603c38c0940ce130ff2404a4a66d3347b02519d10eaf82012aa4240f0258095d8dc91593604ad8573b7e7201f0315f5018301333e55faaff809932ac5e2a0404cdad79d5b120268730e7bae201339633963bec09a2dff5e35b004d5221a5f1740268b982ef44181345031c192f409ac1fa0be14004d33a57d294b0269092a6e5ee00ff1fa193428009d6d27d8d8b604e5d7bd347e6027831fb690cd813bb04a0b3aac09d80da0f984204f3eda9a7826027ae70355e28013d05c91800c809efec9492c3204fdae5a3feb2027e4997f905701029d422af37c0a3c666ab2b0a051a63528c050028b01f0273c90146cc969452840a34743bb8f9205153209662a6028944806bc648145a547113a3c0a2601a110230050ed2ae8ce1d028aa8c220000014581ca90e9980853271751fa4052acce14a40702974ff22d6e7014b2a1a640bf80a5582bd384fe052f956b030c30299c1c83f5a0014cc0e7a41c700a62cbcdea342053a6477933b1022f584350b7b0154bf790343980a9f47ecdcef005570882ec59e02a9f8afb1a9c81542402c19b140a9cc8d410f7c0554d0725e10002a9e08953b010154da7fd0c8e00aaa9a5d91b66048f8a704d39c02bafb608631f015d105e452dd40ae772088bd46057f6007b8d9702c138b4674a281616c1066b9fc0b1078ec67b6405942750d26a002cc3f2e0ab96812e817de2da900b709ad153c5605bcc141eb99b02e0ab90f929d0170350cc6f4dc0b7f69bb14d5605bdcc923ac7e02e2edcea56c7017174ec42c4f00b8d0f0f460ae04e7f164281ae02f2bd6e2021e0179fe788857140bcc9631acde605e701025742102f47976a3e58817b929f9af9e80beb90824f04c05f84a0456e7402fd632e0897e01451899d8307c0c3902bb69d9a062141a5065400310245d60728018791d7c9b6880c3696068ad1806178115d89fa030d94a453dc10186f01d65033c0a38c08887050063be0fff5b7f031c2e304b17d018d29515120640c7151dd0b11a063b3e66814f9031ed3bc686038190126290623c0acb567901eb006626f39009bf03325458d6f7e819a1b56d315f00cd325eee8f82066bb884396f30336bfd59a6b8819bbdc4e072a00b2746eb7f29406921d7a6e49a034b326788f7d81a622283724e00d39163a78330069fbea429c3c0351bb3bdfe1d81aa60353318400ba1c117a681206d95dd28a5c30370fdbc313ef01b9a9883dc8700dd3c761afd9606ec678c4671703779f785482781bcc33a87ce900c44d8d655b5407199cec0d114038d6fad758dc81c768bda1ca740e4325426780e07291fe57b21f039708348b9518190a670ceaf8c0ead06a85ec800757e534e95a803ad61e959f5e81d706150ebfb40eb846a81c182075c8a4cf4b1203af306f18d2f81a1b9c5719bc80f08d56b8a3e007848a3d1c8b103c351dfdd80f01e24f3f3454ac0f167b6154c7c078f0474b54ca035776189222781ef9e3329a0a00f7c2b9b9dfbc07be96f1c59c603e0ca74fb0d301f1b8317a11200e3d16c97693c07f32cd9f227803fd549ee592e8201070a6071c4101e9899c24e0081a7daa6447103baed79d35e802127cb3ffe83810a8afb16b400085d5eff5c63204326c79e363681ea12291d362c11279a7d872aa08975fbafabd8044e813f910bc0229023a9c7d8011588ffbb4320080467750a07f046b161b1d0b98237e5b527b85c11cea1604fa9808ec02989a51c0414641f7f19a8245ecc696f900123234e8867ce091d706df3e360491cde9827ab824ae1778367f411199ba2931ca09618b357b5db04b10b63987630259e308e5e2b412e4cbfbe7fa008bdf7170fb1304da4f7f2877b82714e96dc7ea813a8bf240aaf409e5580e5d4dc049aefcb0a2f90289fec0cf35801469883f06d5c0a3ff2f28543a04e2cef0c3b09029e6f1590ae8c15216626e29500a9e4feb8239f050fb7420460182b25a80e6d2d815b2af90575840ae1143e5f1090532beeac736e82c779b08f2c04165dfdf2170c60b39bea5a42ed0563af399487102dd49e63e7cf416f1a860ccf3a0b8ef8d5ac0d005967dd0e595b02f64571e84d4c17f91e21460320c14d270ecf5b05dcaa5e398ea031a8b04d29ba018fdeea8374140c29397c86463067228e00f0588342225e24f6d01a3d3ab33219c0cca00137674d06b405337ad8d0361d8c89edbdc1a4f96f08a5ec0de363b67394f06f9d73a3ad268387c1c76b35541baf096b1e4180e82f76be9e9507354c5dc8e3683bb76d93b5c281e5c7b61ac54a0f25280e0177a07d5c86de281a83e983cadc2950206a14b30c302106b433fc0c6108339f33d352b843b98a6906c2021c98b65a92fc116dd662aa1ff08d80260911f1047259c87b652424b642e2bc2f41288f10f726720999eb8a974ee04da9786ca44442833c616c5c5a1459bd569debc0a878e33aabed055dd9f598f4802b8109a4912721673023216d0f0b767731e899f85f0f597900e0030b88fd3bb8081954fc4597beb0d1d1383f6c0f06c4256635d7a437cf042213c101ce7c413dbad80f1439e8e8c7787dcfb9662beec421518beb7ac622bbddb6717c6124f2235c021989ac8e8476783c529e41b3c151c2c58e49cb361f17f79ae9de29c8d1e57dff7ccdc74796c6ae5d5a41e3376d3514d266b3bed737aa177bbe2310d050fdd486e66e8730b7be2bc80ce6
theorem c45 : lev 0x1000031af0c2a2293 7 617 (full 200 v44) (full 200 v44) v45=true:=by rw [← ShrincsGolfCandidate.Match.Cost.Folded.same]; decide +kernel
end A156.Tilt
end
section
set_option Elab.async false
namespace A156.Tilt
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
open Shp
def J : ℕ → Jn
 | 0=>⟨3,2870,0x10d26ab9f0123b98fa44d073bcb40c1d4,241307699204003,241307699204028,0xffffe491087a6efd,0x1000000000bc263c5,0x107d63c6d181452ed,0x14390a18fbf194f3f⟩
 | 1=>⟨3,3013,0x1242b2da273d0fba564f6c2be0a8ea386,266615902723168,266615902723193,0xffffe1b0785131d0,0x1000000000e5af56f,0x109a07242b336c5fa,0x1400d4d869f3dd77b⟩
 | 2=>⟨3,3714,0xe8d495e5ac09d2eb7ddc5f1ee1b8caab,201372610555530,201372610555555,0xffffe91b4b2eadf4,0x10000000008306f12,0x107ffb5e37aec2124,0x14f9da985ae1e7ecc⟩
 | 4=>⟨3,2512,0x11d19074c576fa604f0bc6dc1b7196a73,258841345716458,258841345716483,0xffffe292bd131276,0x1000000000d87c24c,0x103d268e558ef6903,0x13aa820f34b500049⟩
 | 5=>⟨3,2512,0x11d19074c576fa604f0bc6dc1b7196a73,258841345716458,258841345716483,0xffffe292bd131276,0x1000000000d87c24c,0x104ad9e9847db70b2,0x13bb19a2a5d5e1f13⟩
 | _=>⟨3,2512,0x11d19074c576fa604f0bc6dc1b7196a73,258841345716458,258841345716483,0xffffe292bd131276,0x1000000000d87c24c,0x105977dc16adeac0a,0x13cccd5008b963a11⟩
end A156.Tilt
end


