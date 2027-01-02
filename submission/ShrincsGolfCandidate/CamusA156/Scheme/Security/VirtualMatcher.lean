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
  v.toNat%2^120 + v.toNat/2^128 % 2^64 % 170 * 2^120:=by
 rw [project,BitVec.toNat_ofNat]
 apply Nat.mod_eq_of_lt
 have:=Nat.mod_lt v.toNat (show 0 < 2^120 by decide)
 have:=Nat.mod_lt (v.toNat/2^128%2^64) (show 0 < 170 by decide)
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
    refine card_le_card_of_injOn (fun v=>(v.toNat / 2 ^ 120 % 2 ^ 8,v.toNat / 2 ^ 128 % 2 ^ 64 / 170,v.toNat / 2 ^ 192)) (fun v _ => ?_) fun v hv w hw e => ?_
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
theorem fee_s0_0 : fee 4 4241 1109372 0x80000000000000011272210000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 4241 1109371 2555552 4083 1367 37 (checker _ _ _ _ _ _ _ MatchCheck.s0_0)) _).trans ?_
 norm_num
theorem fee_s0_1 : fee 8 1111 4241 0x800000000000000012d5910000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 8 1111 4240 26979 3696 40 37 (checker _ _ _ _ _ _ _ MatchCheck.s0_1)) _).trans ?_
 norm_num
theorem fee_s0_2 : fee 7 428 1111 0x800000000000000002cb900000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 7 428 1110 23143 3426 38 37 (checker _ _ _ _ _ _ _ MatchCheck.s0_2)) _).trans ?_
 norm_num
theorem fee_s0_3 : fee 6 204 428 0x800000000000000000a2900000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 6 204 427 24559 3205 38 37 (checker _ _ _ _ _ _ _ MatchCheck.s0_3)) _).trans ?_
 norm_num
theorem fee_s0_4 : fee 5 112 204 0x80000000000000000031000000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 5 112 203 29601 3083 41 37 (checker _ _ _ _ _ _ _ MatchCheck.s0_4)) _).trans ?_
 norm_num
theorem fee_s0_5 : fee 4 68 112 0x80000000000000000012100000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 68 111 38254 3062 46 37 (checker _ _ _ _ _ _ _ MatchCheck.s0_5)) _).trans ?_
 norm_num
theorem fee_s0_6 : fee 4 59 68 0x8000000000000000000d990000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 59 67 32784 2856 43 37 (checker _ _ _ _ _ _ _ MatchCheck.s0_6)) _).trans ?_
 norm_num
theorem fee_s0_z : fee 0 8 59 0x400000000000000000001:=by
 unfold fee
 rw [no_bits 8 59 (by decide)]
 norm_num
theorem fee_s1_0 : fee 4 4357 1170431 0x40000000000000121aa190000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 4357 1170430 2651556 4083 1417 42 (checker _ _ _ _ _ _ _ MatchCheck.s1_0)) _).trans ?_
 norm_num
theorem fee_s1_1 : fee 8 1129 4357 0x4000000000000001373110000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 8 1129 4356 27905 3685 40 42 (checker _ _ _ _ _ _ _ MatchCheck.s1_1)) _).trans ?_
 norm_num
theorem fee_s1_2 : fee 7 435 1129 0x40000000000000002e3290000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 7 435 1128 23968 3410 38 42 (checker _ _ _ _ _ _ _ MatchCheck.s1_2)) _).trans ?_
 norm_num
theorem fee_s1_3 : fee 6 209 435 0x40000000000000000aaa10000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 6 209 434 25611 3195 39 42 (checker _ _ _ _ _ _ _ MatchCheck.s1_3)) _).trans ?_
 norm_num
theorem fee_s1_4 : fee 5 115 209 0x4000000000000000033a90000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 5 115 208 30815 3075 42 42 (checker _ _ _ _ _ _ _ MatchCheck.s1_4)) _).trans ?_
 norm_num
theorem fee_s1_5 : fee 4 70 115 0x4000000000000000013240000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 70 114 39661 3054 46 42 (checker _ _ _ _ _ _ _ MatchCheck.s1_5)) _).trans ?_
 norm_num
theorem fee_s1_6 : fee 3 48 70 0x4000000000000000009000000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 3 48 69 55342 3160 55 42 (checker _ _ _ _ _ _ _ MatchCheck.s1_6)) _).trans ?_
 norm_num
theorem fee_s1_7 : fee 3 44 48 0x4000000000000000007900000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 3 44 47 50032 3025 52 42 (checker _ _ _ _ _ _ _ MatchCheck.s1_7)) _).trans ?_
 norm_num
theorem fee_s1_z7 : fee 0 7 44 0x310000000000000000001:=by
 unfold fee
 rw [no_bits 7 44 (by decide)]
 norm_num
theorem fee_s1_z6 : fee 0 7 48 0x310000000000000000001:=by
 unfold fee
 rw [no_bits 7 48 (by decide)]
 norm_num
theorem fee_s2_0 : fee 4 4959 1517340 0x20000000000001773d410000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 4959 1517339 3044525 4084 1624 47 (checker _ _ _ _ _ _ _ MatchCheck.s2_0)) _).trans ?_
 norm_num
theorem fee_s2_1 : fee 8 1204 4959 0x20000000000000161e900000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 8 1204 4958 30266 3696 41 47 (checker _ _ _ _ _ _ _ MatchCheck.s2_1)) _).trans ?_
 norm_num
theorem fee_s2_2 : fee 7 450 1204 0x200000000000000317040000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 7 450 1203 25218 3411 39 47 (checker _ _ _ _ _ _ _ MatchCheck.s2_2)) _).trans ?_
 norm_num
theorem fee_s2_3 : fee 6 214 450 0x2000000000000000b2e40000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 6 214 449 26639 3188 39 47 (checker _ _ _ _ _ _ _ MatchCheck.s2_3)) _).trans ?_
 norm_num
theorem fee_s2_4 : fee 5 118 214 0x200000000000000036640000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 5 118 213 31982 3070 42 47 (checker _ _ _ _ _ _ _ MatchCheck.s2_4)) _).trans ?_
 norm_num
theorem fee_s2_5 : fee 4 73 118 0x200000000000000014d10000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 73 117 41628 3067 47 47 (checker _ _ _ _ _ _ _ MatchCheck.s2_5)) _).trans ?_
 norm_num
theorem fee_s2_6 : fee 4 64 73 0x200000000000000010000000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 64 72 36018 2867 44 47 (checker _ _ _ _ _ _ _ MatchCheck.s2_6)) _).trans ?_
 norm_num
theorem fee_s2_z : fee 0 8 64 0x400000000000000000001:=by
 unfold fee
 rw [no_bits 8 64 (by decide)]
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
theorem fee_s3_z : fee 0 11 94 0x790000000000000000001:=by
 unfold fee
 rw [no_bits 11 94 (by decide)]
 norm_num
theorem fee_s4_0 : fee 4 3676 832727 0x1000000000000000000ce31100000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 4 3676 832726 1735636 4085 937 28 (checker _ _ _ _ _ _ _ MatchCheck.s4_0)) _).trans ?_
 norm_num
theorem fee_s4_1 : fee 9 1460 3676 0x2000000000000000002086900000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 9 1460 3675 15647 3670 34 31 (checker _ _ _ _ _ _ _ MatchCheck.s4_1)) _).trans ?_
 norm_num
theorem fee_s4_2 : fee 7 479 1460 0x2000000000000000000380410000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 7 479 1459 25296 3529 39 31 (checker _ _ _ _ _ _ _ MatchCheck.s4_2)) _).trans ?_
 norm_num
theorem fee_s4_3 : fee 3 81 479 0x2000000000000000000019a10000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 3 81 478 97857 3666 77 31 (checker _ _ _ _ _ _ _ MatchCheck.s4_3)) _).trans ?_
 norm_num
theorem fee_s4_4 : fee 3 45 81 0x2000000000000000000007e90000000000000000000:=by
 unfold fee
 refine (add_le_add_left (Num.check_sound 3 45 80 51985 3197 53 31 (checker _ _ _ _ _ _ _ MatchCheck.s4_4)) _).trans ?_
 norm_num
theorem fee_s4_z2 : fee 0 22 479 0x1e40000000000000000001:=by
 unfold fee
 rw [no_bits 22 479 (by decide)]
 norm_num
theorem fee_s4_z3 : fee 0 22 81 0x1e40000000000000000001:=by
 unfold fee
 rw [no_bits 22 81 (by decide)]
 norm_num
theorem fee_s4_z4 : fee 0 22 45 0x1e40000000000000000001:=by
 unfold fee
 rw [no_bits 22 45 (by decide)]
 norm_num
def s0 : Shp := .tip 8
theorem s0_ok : Priced s0 0:=leaf 8
def s1 : Shp := .join 0 59 s0 s0
theorem s1_ok : Priced s1 0x400000000000000000001 :=
 join s0_ok s0_ok fee_s0_z rfl rfl (by decide) (by decide) (by decide)
def s2 : Shp := .join 4 68 s1 s1
theorem s2_ok : Priced s2 0x8000000000000000000e190000000000000000002 :=
 join s1_ok s1_ok fee_s0_6 rfl rfl (by decide) (by decide) (by decide)
def s3 : Shp := .join 4 112 s2 s2
theorem s3_ok : Priced s3 0x18000000000000000002e420000000000000000004 :=
 join s2_ok s2_ok fee_s0_5 rfl rfl (by decide) (by decide) (by decide)
def s4 : Shp := .join 5 204 s3 s3
theorem s4_ok : Priced s4 0x38000000000000000008d840000000000000000008 :=
 join s3_ok s3_ok fee_s0_4 rfl rfl (by decide) (by decide) (by decide)
def s5 : Shp := .join 6 428 s4 s4
theorem s5_ok : Priced s5 0x7800000000000000001bd980000000000000000010 :=
 join s4_ok s4_ok fee_s0_3 rfl rfl (by decide) (by decide) (by decide)
def s6 : Shp := .join 7 1111 s5 s5
theorem s6_ok : Priced s6 0xf80000000000000000646c00000000000000000020 :=
 join s5_ok s5_ok fee_s0_2 rfl rfl (by decide) (by decide) (by decide)
def s7 : Shp := .join 8 4241 s6 s6
theorem s7_ok : Priced s7 0x1f80000000000000001f63110000000000000000040 :=
 join s6_ok s6_ok fee_s0_1 rfl rfl (by decide) (by decide) (by decide)
def s8 : Shp := .join 4 1109372 s7 s7
theorem s8_ok : Priced s8 0x3f80000000000000015138430000000000000000080 :=
 join s7_ok s7_ok fee_s0_0 rfl rfl (by decide) (by decide) (by decide)
def s68 : Shp := .tip 7
theorem s68_ok : Priced s68 0:=leaf 7
def s9 : Shp := .join 0 44 s68 s68
theorem s9_ok : Priced s9 0x310000000000000000001 :=
 join s68_ok s68_ok fee_s1_z7 rfl rfl (by decide) (by decide) (by decide)
def s10 : Shp := .join 3 48 s9 s9
theorem s10_ok : Priced s10 0x4000000000000000007f20000000000000000002 :=
 join s9_ok s9_ok fee_s1_7 rfl rfl (by decide) (by decide) (by decide)
def s11 : Shp := .join 3 70 s10 s10
theorem s11_ok : Priced s11 0xc000000000000000018e40000000000000000004 :=
 join s10_ok s10_ok fee_s1_6 rfl rfl (by decide) (by decide) (by decide)
def s12 : Shp := .join 4 115 s11 s11
theorem s12_ok : Priced s12 0x1c000000000000000044ec0000000000000000008 :=
 join s11_ok s11_ok fee_s1_5 rfl rfl (by decide) (by decide) (by decide)
def s13 : Shp := .join 5 209 s12 s12
theorem s13_ok : Priced s13 0x3c0000000000000000bd810000000000000000010 :=
 join s12_ok s12_ok fee_s1_4 rfl rfl (by decide) (by decide) (by decide)
def s14 : Shp := .join 6 435 s13 s13
theorem s14_ok : Priced s14 0x7c000000000000000225a30000000000000000020 :=
 join s13_ok s13_ok fee_s1_3 rfl rfl (by decide) (by decide) (by decide)
def s15 : Shp := .join 7 1129 s14 s14
theorem s15_ok : Priced s15 0xfc00000000000000072e6f0000000000000000040 :=
 join s14_ok s14_ok fee_s1_2 rfl rfl (by decide) (by decide) (by decide)
def s16 : Shp := .join 8 4357 s15 s15
theorem s16_ok : Priced s16 0x1fc0000000000000021cfef0000000000000000080 :=
 join s15_ok s15_ok fee_s1_1 rfl rfl (by decide) (by decide) (by decide)
def s17 : Shp := .join 0 48 s68 s68
theorem s17_ok : Priced s17 0x310000000000000000001 :=
 join s68_ok s68_ok fee_s1_z6 rfl rfl (by decide) (by decide) (by decide)
def s18 : Shp := .join 3 70 s17 s17
theorem s18_ok : Priced s18 0x4000000000000000009620000000000000000002 :=
 join s17_ok s17_ok fee_s1_6 rfl rfl (by decide) (by decide) (by decide)
def s19 : Shp := .join 4 115 s18 s18
theorem s19_ok : Priced s19 0xc000000000000000025e80000000000000000004 :=
 join s18_ok s18_ok fee_s1_5 rfl rfl (by decide) (by decide) (by decide)
def s20 : Shp := .join 5 209 s19 s19
theorem s20_ok : Priced s20 0x1c00000000000000007f790000000000000000008 :=
 join s19_ok s19_ok fee_s1_4 rfl rfl (by decide) (by decide) (by decide)
def s21 : Shp := .join 6 435 s13 s20
theorem s21_ok : Priced s21 0x5c0000000000000001e79b0000000000000000018 :=
 join s13_ok s20_ok fee_s1_3 rfl rfl (by decide) (by decide) (by decide)
def s22 : Shp := .join 7 1129 s14 s21
theorem s22_ok : Priced s22 0xdc0000000000000006f0670000000000000000038 :=
 join s14_ok s21_ok fee_s1_2 rfl rfl (by decide) (by decide) (by decide)
def s23 : Shp := .join 8 4357 s15 s22
theorem s23_ok : Priced s23 0x1dc000000000000002191e70000000000000000078 :=
 join s15_ok s22_ok fee_s1_1 rfl rfl (by decide) (by decide) (by decide)
def s24 : Shp := .join 4 1170431 s16 s23
theorem s24_ok : Priced s24 0x3dc00000000000001650bef00000000000000000f8 :=
 join s16_ok s23_ok fee_s1_0 rfl rfl (by decide) (by decide) (by decide)
def s25 : Shp := .join 0 64 s0 s0
theorem s25_ok : Priced s25 0x400000000000000000001 :=
 join s0_ok s0_ok fee_s2_z rfl rfl (by decide) (by decide) (by decide)
def s26 : Shp := .join 4 73 s25 s25
theorem s26_ok : Priced s26 0x200000000000000010800000000000000000002 :=
 join s25_ok s25_ok fee_s2_6 rfl rfl (by decide) (by decide) (by decide)
def s27 : Shp := .join 4 118 s26 s26
theorem s27_ok : Priced s27 0x600000000000000035d10000000000000000004 :=
 join s26_ok s26_ok fee_s2_5 rfl rfl (by decide) (by decide) (by decide)
def s28 : Shp := .join 5 214 s27 s27
theorem s28_ok : Priced s28 0xe000000000000000a2060000000000000000008 :=
 join s27_ok s27_ok fee_s2_4 rfl rfl (by decide) (by decide) (by decide)
def s29 : Shp := .join 6 450 s28 s28
theorem s29_ok : Priced s29 0x1e000000000000001f6f00000000000000000010 :=
 join s28_ok s28_ok fee_s2_3 rfl rfl (by decide) (by decide) (by decide)
def s30 : Shp := .join 7 1204 s29 s29
theorem s30_ok : Priced s30 0x3e00000000000000704e40000000000000000020 :=
 join s29_ok s29_ok fee_s2_2 rfl rfl (by decide) (by decide) (by decide)
def s31 : Shp := .join 8 4959 s30 s30
theorem s31_ok : Priced s31 0x7e00000000000002428580000000000000000040 :=
 join s30_ok s30_ok fee_s2_1 rfl rfl (by decide) (by decide) (by decide)
def s32 : Shp := .join 4 1517340 s31 s31
theorem s32_ok : Priced s32 0xfe0000000000001bf8df10000000000000000080 :=
 join s31_ok s31_ok fee_s2_0 rfl rfl (by decide) (by decide) (by decide)
def s33 : Shp := .tip 11
theorem s33_ok : Priced s33 0:=leaf 11
def s34 : Shp := .join 0 94 s33 s33
theorem s34_ok : Priced s34 0x790000000000000000001 :=
 join s33_ok s33_ok fee_s3_z rfl rfl (by decide) (by decide) (by decide)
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
 join s33_ok s33_ok fee_s3_z rfl rfl (by decide) (by decide) (by decide)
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
def s52 : Shp := .tip 22
theorem s52_ok : Priced s52 0:=leaf 22
def s53 : Shp := .join 0 479 s52 s52
theorem s53_ok : Priced s53 0x1e40000000000000000001 :=
 join s52_ok s52_ok fee_s4_z2 rfl rfl (by decide) (by decide) (by decide)
def s54 : Shp := .join 7 1460 s53 s53
theorem s54_ok : Priced s54 0x2000000000000000000384090000000000000000002 :=
 join s53_ok s53_ok fee_s4_2 rfl rfl (by decide) (by decide) (by decide)
def s55 : Shp := .join 9 3676 s54 s54
theorem s55_ok : Priced s55 0x600000000000000000278ea20000000000000000004 :=
 join s54_ok s54_ok fee_s4_1 rfl rfl (by decide) (by decide) (by decide)
def s56 : Shp := .join 4 832727 s55 s55
theorem s56_ok : Priced s56 0x1c000000000000000011d4e540000000000000000008 :=
 join s55_ok s55_ok fee_s4_0 rfl rfl (by decide) (by decide) (by decide)
def s57 : Shp := .join 0 81 s52 s52
theorem s57_ok : Priced s57 0x1e40000000000000000001 :=
 join s52_ok s52_ok fee_s4_z3 rfl rfl (by decide) (by decide) (by decide)
def s58 : Shp := .join 3 479 s57 s57
theorem s58_ok : Priced s58 0x200000000000000000001d690000000000000000002 :=
 join s57_ok s57_ok fee_s4_3 rfl rfl (by decide) (by decide) (by decide)
def s59 : Shp := .join 7 1460 s58 s58
theorem s59_ok : Priced s59 0x60000000000000000003bb130000000000000000004 :=
 join s58_ok s58_ok fee_s4_2 rfl rfl (by decide) (by decide) (by decide)
def s60 : Shp := .join 9 3676 s59 s59
theorem s60_ok : Priced s60 0xe0000000000000000027fcb60000000000000000008 :=
 join s59_ok s59_ok fee_s4_1 rfl rfl (by decide) (by decide) (by decide)
def s61 : Shp := .join 4 832727 s60 s60
theorem s61_ok : Priced s61 0x2c000000000000000011e2a7c0000000000000000010 :=
 join s60_ok s60_ok fee_s4_0 rfl rfl (by decide) (by decide) (by decide)
def s62 : Shp := .join 0 45 s52 s52
theorem s62_ok : Priced s62 0x1e40000000000000000001 :=
 join s52_ok s52_ok fee_s4_z4 rfl rfl (by decide) (by decide) (by decide)
def s63 : Shp := .join 3 81 s62 s62
theorem s63_ok : Priced s63 0x200000000000000000000bb10000000000000000002 :=
 join s62_ok s62_ok fee_s4_4 rfl rfl (by decide) (by decide) (by decide)
def s64 : Shp := .join 3 479 s63 s63
theorem s64_ok : Priced s64 0x6000000000000000000031030000000000000000004 :=
 join s63_ok s63_ok fee_s4_3 rfl rfl (by decide) (by decide) (by decide)
def s65 : Shp := .join 7 1460 s64 s64
theorem s65_ok : Priced s65 0xe0000000000000000003e2470000000000000000008 :=
 join s64_ok s64_ok fee_s4_2 rfl rfl (by decide) (by decide) (by decide)
def s66 : Shp := .join 9 3676 s65 s65
theorem s66_ok : Priced s66 0x1e00000000000000000284b1e0000000000000000010 :=
 join s65_ok s65_ok fee_s4_1 rfl rfl (by decide) (by decide) (by decide)
def s67 : Shp := .join 4 832727 s66 s66
theorem s67_ok : Priced s67 0x4c000000000000000011ec74c0000000000000000020 :=
 join s66_ok s66_ok fee_s4_0 rfl rfl (by decide) (by decide) (by decide)
theorem exact_0 : shape (Frozen.htShape 0)=s8:=by rfl
theorem price_0 : Priced (shape (Frozen.htShape 0)) 0x3f80000000000000015138430000000000000000080:=by
 rw [exact_0]
 exact s8_ok
theorem ideal_0 : fail (Frozen.htShape 0) ≤ 1/2^30 :=
 bound price_0 (by norm_num)
theorem exact_1 : shape (Frozen.htShape 1)=s24:=by rfl
theorem price_1 : Priced (shape (Frozen.htShape 1)) 0x3dc00000000000001650bef00000000000000000f8:=by
 rw [exact_1]
 exact s24_ok
theorem ideal_1 : fail (Frozen.htShape 1) ≤ 1/2^34 :=
 bound price_1 (by norm_num)
theorem exact_2 : shape (Frozen.htShape 2)=s32:=by rfl
theorem price_2 : Priced (shape (Frozen.htShape 2)) 0xfe0000000000001bf8df10000000000000000080:=by
 rw [exact_2]
 exact s32_ok
theorem ideal_2 : fail (Frozen.htShape 2) ≤ 1/2^40 :=
 bound price_2 (by norm_num)
theorem exact_3 : shape (Frozen.htShape 3)=s51:=by rfl
theorem price_3 : Priced (shape (Frozen.htShape 3)) 0x7c3cc70066000000000000067:=by
 rw [exact_3]
 exact s51_ok
theorem exact_4 : shape (Frozen.ownerShape 4)=s56:=by rfl
theorem price_4 : Priced (shape (Frozen.ownerShape 4)) 0x1c000000000000000011d4e540000000000000000008:=by
 rw [exact_4]
 exact s56_ok
theorem ideal_4 : fail (Frozen.ownerShape 4) ≤ 1/2^27 :=
 bound price_4 (by norm_num)
theorem exact_5 : shape (Frozen.ownerShape 5)=s61:=by rfl
theorem price_5 : Priced (shape (Frozen.ownerShape 5)) 0x2c000000000000000011e2a7c0000000000000000010:=by
 rw [exact_5]
 exact s61_ok
theorem ideal_5 : fail (Frozen.ownerShape 5) ≤ 1/2^26 :=
 bound price_5 (by norm_num)
theorem exact_6 : shape (Frozen.ownerShape 6)=s67:=by rfl
theorem price_6 : Priced (shape (Frozen.ownerShape 6)) 0x4c000000000000000011ec74c0000000000000000020:=by
 rw [exact_6]
 exact s67_ok
theorem ideal_6 : fail (Frozen.ownerShape 6) ≤ 1/2^25 :=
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
theorem excess_0 : excess (shape (Frozen.htShape 0))=0x544e10c00000000000000000129215e0768c300:=by
 rw [exact_0]
 decide +kernel
theorem joint_0 (A : Scan (project 120) residue) :
  pr (fun o : Shp.Orc Node Answer (shape (Frozen.htShape 0)) => ¬ Ready A (shape (Frozen.htShape 0)) o) ≤ 1/2^30 :=
 ready_dyadic A price_0 excess_0 (by norm_num)
theorem excess_1 : excess (shape (Frozen.htShape 1))=0x5942fbc0000000000000000014adbf84c8a0700:=by
 rw [exact_1]
 decide +kernel
theorem joint_1 (A : Scan (project 120) residue) :
  pr (fun o : Shp.Orc Node Answer (shape (Frozen.htShape 1)) => ¬ Ready A (shape (Frozen.htShape 1)) o) ≤ 1/2^34 :=
 ready_dyadic A price_1 excess_1 (by norm_num)
theorem excess_2 : excess (shape (Frozen.htShape 2))=0x6fe37c40000000000000000022a0253afaa6100:=by
 rw [exact_2]
 decide +kernel
theorem joint_2 (A : Scan (project 120) residue) :
  pr (fun o : Shp.Orc Node Answer (shape (Frozen.htShape 2)) => ¬ Ready A (shape (Frozen.htShape 2)) o) ≤ 1/2^40 :=
 ready_dyadic A price_2 excess_2 (by norm_num)
theorem excess_4 : excess (shape (Frozen.ownerShape 4))=0x4753950000000000000000000ae87dbd61d8400:=by
 rw [exact_4]
 decide +kernel
theorem joint_4 (A : Scan (project 120) residue) :
  pr (fun o : Shp.Orc Node Answer (shape (Frozen.ownerShape 4)) => ¬ Ready A (shape (Frozen.ownerShape 4)) o) ≤ 1/2^27 :=
 ready_dyadic A price_4 excess_4 (by norm_num)
theorem excess_5 : excess (shape (Frozen.ownerShape 5))=0x478a9f0000000000000000000ae87f079700c00:=by
 rw [exact_5]
 decide +kernel
theorem joint_5 (A : Scan (project 120) residue) :
  pr (fun o : Shp.Orc Node Answer (shape (Frozen.ownerShape 5)) => ¬ Ready A (shape (Frozen.ownerShape 5)) o) ≤ 1/2^26 :=
 ready_dyadic A price_5 excess_5 (by norm_num)
theorem excess_6 : excess (shape (Frozen.ownerShape 6))=0x47b1d30000000000000000000ae87f49bc21c00:=by
 rw [exact_6]
 decide +kernel
theorem joint_6 (A : Scan (project 120) residue) :
  pr (fun o : Shp.Orc Node Answer (shape (Frozen.ownerShape 6)) => ¬ Ready A (shape (Frozen.ownerShape 6)) o) ≤ 1/2^25 :=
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
def v43:List ℕ:=dS4 0x10000635e2200e65e 46 0x3fffffffffff 439 0x31b0aad117e50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c284b13bc40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c25e1e1f740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c2378b0a9800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c210f7fd400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b07a993dd8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c1c3d1f900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c19d3f0218000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c176ac12b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b054064ab10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c129864a500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c102f371600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c0dc609fec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b02d73757c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c08f3b136c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c068a8587000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6c04215a4ec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031b006e0be39000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bff4f05454000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bfce5db748000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bfa7cb21b400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031afe04e24e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bf5aa60d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bf34138de40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bf0d811640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031afb9bba98700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c6bec05c3d7800000000000000000000000000000000000000000000000000000000000000000000000000000000c6be99c9dc4800000000000000000000000000000000000000000000000000000000000000000000000000000000c6be733782980000000000000000000000000000000000000000000000000000000000000000000031af93294c1a000000000000000000000000000000000000000000000000000000000000000000000c6be2612e5ac000000000000000000000000000000000000000000000000000000000c6bdff80a274000000000000000000000000000000000000000000000000000000000c6bdd8ee66b000000000000000000000000000000000000000000000031af6c970c9d0000000000000000000000000000000000000000000000c6bd8bca05ac0000000000000000000000000000000000c6bd6537e0600000000000000000000000000000000000c6bd3ea5c294000000000000000000000031af4604eb1100000000000000000000000c6bcf1819d6c00000000000c6bccaef961800000000000c6bca45d963f1af1f72e777
theorem c43 : lev 0x1000031af0c2a2293 0 22 t0 t0 v43=true:=by rw [← ShrincsGolfCandidate.Match.Cost.Folded.same]; decide +kernel
def v44:List ℕ:=dS4 0x1000859184a2c2062 50 0x3ffffffffffff 698 0x1b29a77645ed86be3b22def001a8bf2b6873fc6e76f17c29b31b3d6ceec40186ba5c2c371f01aba8fa7564146a89d00c671f16d54bc59da1c5b448240682a16d0953bb474059d283bcacc11782dc7e060986285b32571ba195a0e8d10aac667204dda6c8198cb47e4cf5c6547f231b5fd19098abc5e8e4631a5374e85c1893327dfe9385fda7e24fdac184c08fb2f83c61374d9ce3d718d362ce4efb86229d776775e183f78c095db860547bed1aee1802d577b7dc45fd9896ca5f5178a5062cde286007f238f1a31803cdfb447d4615415b30303198106ba5dd4469beef4a95eb1ad87a76e7db46b623bb7023e1a9fa048cf0dc67966f51021c1a1b5d1f9b584676ab00934571569935df0fa45502d88d8518152bf8f4abf0c56a26860f48a15a76b0a806d45594001e280b153869e5c455c5210fc33570f151d2363d85bc5445a6f7337515021667d80d8542c23ae091d150d65b849524542f2b7e01911593ca90a23605a2d22f7932a16b14325f94b45e68244f0e7217aac6ce86f6c5df5b25e2352173d1f7a5e1ac5c487427556016d3ed73bab905a76c22ae3a4167c79493ad10599644680e0d15ce2558a36405bd0361d2f4b16ccfb3a6ddac5a19167882531654b16ea206c58d6a36d2867163446591d92058b546f6d713162794cf4aea05665c3f7cf3416d125e171d6c5f70d43b3d4e188e924f58580636249bf83e813e78b05f10ec4f0b16fa011d13ab5822a77744dc04a98a96912b3de268b1444cf2d44301d1132294ef051404c083624b92f12ead991cd22c4b74de4e57e1131c1244d389c4da25c4bd14013172184a81644bef6232db7012cb03901691c48d3ce16298912c359d93643c4b306ea0d85c12b7b836b10d84b17d4b176c512ba078cd9d284c636a8f7b5113cc4b745164c51f17775d42d14d145283f98451713ddab308150809f229c3c53cf8d4d86d214b3f8769dbcc525834fa2cdb1455b0607f028510eb31bed34141197a87dbe4501bff097f8d1316527664d4c50c2997cbe8d148e50a416b54514ed9ef5a901420a188fc9604fca4602c18113ea3ca7dbf3c4f31ea3db99813d8201da1ccc4c2993ea039d1408ddfb8bab852dfc25b8c381575ba7a7b9205814c93de5fd162e0179e7e0458e2a3938384108cb50e7d23841e059448f3c105f6e78622583d6c465495d8103b4c965b1f84071962b9eb3100d9f19084b03fe974b4e17c0fe551df582783f4c9e0326030fca7b4e4872c40c18a269ada104465e8997844041daaf13380f27a364c07083fdac08985fd0fe225cba9bd83f3d0e99211f0fc1df796af243f14b2f7c8cb0fc4d222f33a03efaf51c5c0a0fe0ef0f49f7c41a11e1cea8110ee649f28ce04201c01638eb119990c0ac52c46ea98d2d4d811b41bf1c9f6c46608de486e3117728468abd0459058176fc6113c60fdec908445cc6c33fd211038f08116d43f6083a9315c10fb86127b4ac4389e6ebdf1a10e105835a1f443e3cec59b6211429fda08e7c44c1495d9e191102209d8adc0436bdbfc726e10cc935174f6c430d1b4cbf780fd349634e070433c3984e90010e06e04b474444ffeb98b03711d8c28eb111449599837ae811293ba4362a504ace388a117512ba5cb15197446c7a2ddeb56129f45fb66a5449eadde98d4112484eb50f2ac48bb63a2a099120f3566278f447ace023032d11e7b7b32667847383513497510d548bc7974c497f6d0f1d3c1254b06d3b8d030752d9ec86d0c092c90fd7c02fe7171563900bedb974864f82f930b347a430bde0c2000c402f65df363c540bd6531dee8102f52a046508e0acee96f737603090a937a4070c6f680e5172432e11412031f0cf68c42019243485517ae2480d3c84881ef2c3525e312a8a40d4b1dc5d582c35102b4b6e550d3756795af90349bddf8d3cb0beb0b705ff54348d8c0e44740d0d8bdbee9b833e54fef55440ce74fe5b9bf4335cde479fea0cc95b8334a8032f529c910fb0cb33a1a2c63032aab43f2df90ca3d2b419c2432bc7e4cb94b0be137b45c2c4348d65ea7fb90d0050239152833942d9f09150cd05ddb81a043302b11987d30cb53fca6c9e032b3bd37c9300ca766454d37432a8202b6dc80cd95005ca83c30060b4163310da6587905960378ae0b7896b0e0ce0eddbef438936fa75b320e2d6cf30841438a6c8002a4c0e1d9e8539e10383055dd970b0df8055b13618378bfb3c2d910dcea9670dac0313f546741ee0dd5fa6ede57c3701e387579d0dae33a22ef0c367a41ff9c500d91aba6ecd64361b846ad4b10d7e516121cb0367fb19f26e30dda42435ff803303036595af0dd905b2edbf436f0f170eb470da6d2ec4d450365b9c93ae680d8b99c8350ac360e9407c0ef0d874121bbe2036f0683c298f0e1e12ea85ec0355348f2b8190ee54bb7cdf083c3af54621e70f23004fdeb443c983d0318b70f1c35019526c3c29d07b3bf20ef3f19237c803b6f75df9ff00ec3d0aeb9fec34d1ddd6d6900ed2ba502404c3ae33e2e4f230ea2e985494f03a412e2ed5550e8109d24a8a839d31d7bd1980e6b418b2fd583a915cb096d50d8b95ebe35283bc72e67fb610eca2ef05cdb43ab2c76be4620e96b0ad8c4941d046dd052930746d2068f9d01d35087abe860759f26a455f01df5fb95ab39078c16931da481edea95cbc8607c0cd057bb5c1f79f5e076ee066b5f3aea5c8204a2e4a45db08216dcb9043c205f800f44fc082b6d227018c20751408d8710822a2bd697a420720f69c05608125064407b820593dbee10c0800973000c08202cfd6d4b8c07f90a43889781fd36439016507f07f9f422b01f7ec936d3d307e804c8427bc186790c0548707fabfe7abda01fbb15156da407e2612024cd81f950486ca7307d0dda0aaf4c1f6a3fed340707ccdf1938b301f1fa36f54cb07ca2b10ec5e01ee0fcfd7aba07c808e162e7c1ee6a449552407b979defd3f41f5f0e44161207d3e30a48c8c1a8502d9ae69080d0a14a3090200888e4a4b507f96905fa5b81f8ab988bb3507eb591ee85ac1f632da656cb07d4f21828a8c1f5023798fe607c26b050a7501f47ad01c97b07d0a514bcbcc1f8c70e4be550809cbd24f7f420749e0729ac08494cdda2cb01b970b8c26cf088d3a8a17c4c229955cfff3a08a578527f91022d3d74eb6f408b784e08f57c22b87935513b08bc081f3e84022b725ab670b08a9680cdb75422a3b5859b490895b12160a5c226acccfa9a6088e9ba2842c821fbc306c39a08852903736c819ed167b977b089946718ec3c22507bd91582087f383d37bd022066e810dc50876d12c3c9b4219737e0c58c086f99a2812f021834cc0a65008594310f9a8c217a25e1d3fc0850e571e71a4214905a21a920852fcb3fda38212dd34e2c2f06e5673fc250c22bd7442163308a792719e66822a1cee28cdb08925219eea8021fe50cf8aa2088328f8e7bb021caf1ece6a6086dd4dcd05602218a988c2de089a98342a5d022fc951caf1708e6fcde410c81e303cbcbf360939305013e2c25356dbbac9a094fb2b8cad1c25704fc69eff09618d7d94a00256066232a4f095b8f97e476c255edbe612a60947dca279dd8251b848f8aa3093f85ef8497c24b7e028616e0723c22bb4c042556ef9924e0093fc8972185424e1564cbe3f093010628f8482478506375440917b21ea3fcc2452c48c620e09064fdb8907c23fec95cc304090231113472823db71173f4b08eebb00230d41d9f491a08300914cd9ea7c24241683942dc309406755181802525d5633e420946252e90f9024fbb580dab5093002298834424751fc779a909166820c694824548d8ac6a60919d85a5feac1dd82858c01c0993505a9a7f426c10dfee0c109c797ecf492c27a8a41dcc4a09fdb51c80c682816757d8da50a0c583e964202863a51115670a12fb5c7defc281e91d43da70a0b6eed898382809d143e23d07c9618d09f282880d88c6d6a0a1a4dec8b68c281752c730b409f1a1be2f22c27a78b63ba0309e1ad13d780c274aec18464d09c2d49a98628271a281d5464083d16d23c3c02770a70c553e09ccf876c3b782745f39163d509c5c337a130026edc506c8f909b3f298afb3427b01360438909ff3e806cba027f6296cc98209e9f425838b821cfe32a26fe0a1ad4d1c28f428d71b1b2f590a5ad76053df02a2ededabb090aa768ee947502af0faff86e20ac889f1160fc2b78ce74c1000ae08f123163c246dde693a9b0b060a09953442bf101ca22640af13f35111b02b794b87ccbc0acbf248ef35c2ae44a2204150ab7af3bc56f82aa014322b260a99b406654e823d03c1cca8d0ab3c3a45d9cc2ab489d252470a9e8ea7e68642a47db2900ce0a86a8620b1f82a09fa0831ba0a82f9365bedc29f186d389e80a8f4508b2854245beaafb3d40aff3bc0007742bb0c412a20a0ad642d398b1c2b74c8bfa2d90b0235f02f4502cc4e62cbe4f0b65c7e8d71a42e2e52ba985709e1a12b98dc02fb6180aecbc0bed8230a53242f9c24f317380be71a777bfa42f6a7a2114390bcb160dd574c2eea21c0f7a409d9e71cedee42f51f8466f100bc1b4463bafc2ec9d554e80c0b9fd547269482e3ffafc5dc00b8246bc09cec2ddc27a89bef09f15dd62e3382e64ea3dc4370b923f24b14fc2e1c10521b5e0b7e6e124e5942e638e7547510bc1092ce1a742f9be2e190da0a8e14a26318031ba0d5df0340c9d63616501032f566769b2f0cd2d4bca542c337a166b8e160ce0f24776f203371610c27ad0b245c5b2a05833fc75fe88210ce661c809ae0333b667881070cb98502b455432aaa9dedb420c9929c07f9c02be5a87d9f560cb55ff6ed7303286dcec73f40c9218da70b1032162a78a28d0c7c2a0416b5831d42858b9310c7070f67511c2c63374f763d0cf14e27b94b03476b08b9f290d47c9407ad2c360b121705440db633e4031303773b8f735ce0c7ca2f65520038e2b7194df50e30b8e27d3683887faddb3230e0fbec227d1437ed4f093ec90c2d477fc92b83855e3dff2cd0df9237ecc65c37837d24ae5f0dcd369c1dc4036f449223b6e0c9aed73c43483746a203483e0dc4243ac61ec36e8f75b66cc0db70c166dee8331b5c9e58700ed3442ac14ec3cb5d5e743270f53dd117269c3db02526779f0f758f7ba6fe43929a7fdbfbb0f940c896737c3df345c1ad6a0f62a474287943d1e799b27540d3844a64f1e43daf304c45cb0f49dc268fa083cbc22cc33f40f19e8edd06103c2886e750d60deb3d50dfab03cc82f3a6ad40f2b0ea333c083e2877012ff2104551fc32d2c3df51f93b528110a8e37d0d2044831e1ff72b111e3f69604184438fa147f950fb317f3385d844583f43f46010f9b545beb38435a5cdb3f770fe433ceb43a84318730f8a7810bcaa24f8b5842ac71b7ee510fc842b8fa9644372a8d1f4211161e2e8000d4481f55462e0211ebcc79bd7e04c6a5e8369921310aed94e0444bb77154b2e41205fd51f3a184b64aebd6c6412a7fd26ca56c4a2ec90c2bba113ea7de3be704a63e96d9a58128fc09f8482049f90bb99e2311fecf35e15c04df57911da9a144786baceab0517828120ff4154262e2f0f7854c97793f9031506101095c2050f41f2fe96d14de32a34afdc5303c986fc571375f10d020a0537865404cc514f580d65fc48571ccd8b527b15e36cad43f285d218421d0ae17831572f65005f4b4e11ec7b17a235bc72d4c5c29558c4d6f1748c41f3165c5b0e5a4b2e621745f4d05d0f45ea56c404152186396405121866b0917ba5fb1a4f1e29a75e06bcb4fa7e6a21aae9f37be05868c26b3bfefe1a62deee4525c6895de5bf89d1b86706c1810870ffd0b288411d9a65ecb4f8c77c9202567d71ead233c32a007940c1b8584f1ded09830b0cc7ad4a93d00d4204bcfb6e9c9c86e422acd6b82239e5d70436c8ce5f892887122fd7630be09490421185d9a9262297b2ecc7c9d34bce16c7a27f7a9a8baf40a3c37d37b28e2a6f7e383959cb4f11c27a36c2ea60c675aa00c05c9133342434264293e4280db58805e99e938485d9a1d790fa6a932e59c34367ad4bfb4a529856688e04653f9c66dbcb6188690443dee77d71d424ed16371128c13d1e9
theorem c44 : lev 0x1000031af0c2a2293 7 479 (full 200 v43) (full 200 v43) v44=true:=by rw [← ShrincsGolfCandidate.Match.Cost.Folded.same]; decide +kernel
def v45:List ℕ:=dS4 0x1004814db1b3ac066 53 0x1fffffffffffff 892 0xddf812096aed06ed06e51e75f03821e207d697e1c25a273100380d5fbad13e0a306bd3afcf4c34835f10496c3be21b3f12225f7b20d92ee6f4795186dc0b8fb62224366c18f7f185a1b9057db5791d0db14d48f5de806e9882ccabbd437009522294ac1baf49e2749b70cffa3d8fe1d28681d1499719cc34078b23dbc641a18cdae130660d20968ce03f3868b29ea39125434d85fe7c22dc1a4e47cf2bf030d49bdb229d2a869aae770d49cc355e72eb355481a6d8370561e40c9112771662a863d45db722458326c3f3950de4190aab19da5720ca5cea289fe30647c1938e777032b91534d86461935f1f8591620cb26f70fddaf8656bcd8cfbb8c333f556985f2e197ee6ab4d2c00ce2cba3f39f8866dfce6f02654309caad938c6018449893fe5ba0c3f44a3f002806232e00184c4431b99e44d1d3c18c6661c97d940c8ba14004200063da658fee92432888af6369b219151a346442a0cad198bb0e4906441d19b5f94832ebd4bf905f219451a6fda73b0be5939d3c25a05f44bb061d7642fa2c27bf852e17e378f44b0330be282fc78bd705fb4e1b53b7682f606ffb8dada180a8861b042e0c0bca5b3520a85fd6b994579803085adca5da8c17f3d1e3ee8530c2e1a96ad7e0860792f8b2cc4030497b355142e1676eccdf02730b3280a5d23d785a741ccd3d9102cddc570c81da16be8fb66bc5a0b3e0d95b8b2f85b71b43b7764c2d1d54cafcc0a16d9e0e2a68550b5d871c9fa8785c28eba3b04a42de9273a8f37217111d115fe410b9f3a8af406285cc6d8b75c72c2f1977ddef522175b577e949d60adf5aca4640485680804883cf42c3b68a9c773a15cfe3e1cb6ee0b273d468a341857e4f2389ea182cdc6a7cd5f881618b5ff28a230b429f09bc94a8584dda1dd75d02d2f539c3447416587b7d5c1ac0b4d17c2e7a88859d5600c97c4c2d2c28afa63ec16964b198e0250b4ba650cdc8105ac6d8d0614e428cc75f8b9ca214b6bfffa9e9b0a58283420d918532d4c7f926b029acc435c10ba14def42b14ab30a7b6ea31f4ce053ae128e30dbc2a1be50dfe95c14d479f2d1cf80a982383a4c8685438b42101b442a8dc2891d33e151efbc71dd060aae4c9412bab054cb6826603982ae4ddd2ee2ea1517b7d20c8a00ac3e2cde943f05594230766e042701b529a8db21353671e0cafd09e0d1d13cf1304df1a23fde5cc27f4456d90bbc13b709f2f336d0a10e4eaf3d8404fecccef03cc028c4341c60c961474d41bc76400a3541a68fba10527cfeecfd92c28dcfc1ed3c6a14b6b6250120f0a3bd41300f6a05227cb7836ce4296cfb1db915614a5fd8fc26af0a66a6a8899ff852958c36a27cc29b0395d17a3014cd11215a4370a6678dfc96ca04a6e78ac1ef502497d932ba2d812baede99f1e70949a8792499904b53f1fe5cb9c25623aa416cd212e3a596d13940966dc816b6e184bb52dec448bc25d847991055a12b551340953e09865a075f48684bc351e2e95c82642c2e33d86012f9c36e26dff099baa5954c3c04c505da9bc4d42686ad27ab8b21339fbccc59530987c43d808f284d9e173c7b08826a793a13048213897451b90cf09b47fa67ac2684ecc4fa05ad9c224e685e7acb211643362f2ff608a830b9bb87f0456142ad1699822ffd58492eaa11b8a64a8833808cf6bab973a404769a1291df2c238381458ff1a11fd6f0b6013a08f16159360c30486ac9ee2f604237bafec32214123a988c52b8e090df293f16a7049149566c7064245c30b0668ec1251e87407f43092162078c2f7049632ddce5cf024ac22a367696121babd1fae7909370ed89981d04995effc9a26824f966ba17470126e5fb336fa8094d035a54ed004a1317de9ee68201f5489587620ff848b21605c07e5c1ca01f7684080780536d5420384c4c8416a1035a72c53282080efe5d6568f0413afcf11c7982049d6c7c0c9610644587735bd081b97ed6146c041ad4c68465ac20020bbf744761078fbc51d852082ffbb3d0019041e2fa76378a420f189c751384108726b19d9e3084ed8eafcfbb04277e4963408c219e6deb21bb0107b2ae88142a08858f0aa10d6043cf2cff705c822660eab956b6111521b935b3608b56de5de5a08458c9300929082343569845f8811856c967708208b5203433a06846950120d2bc42386c45b33c3811ad94269c8ce07651601e013803b47f078a81601d6a5629403ee0eee1c18ce0dc076d6e6c4979c03a3e6a1f49c501de5b4a767f700eec853c08c810780713e3802903b9c2aa87c8cc1e177e3a66e120eefa0b35f4d20789c6d4910a903c266e3a3bcf01e39c5694b1d40ece215cb73190797783a3a96e83d1b6a88f72841e5a3589651ac0f50aab4e577c079cdac0e24e303d5a105047a401eaa2f1c159920f55f6771fd85078469c831a6803db46b2bbc9941f24b4a4fb4020f7e0d92dfee107ca6699452da03e5f414f398881f1e1fcc30f9a0fb25c3f7e77207cfa1b5130e403d72876587f7c1faea81274c2e0fe28bb8cad05080015671912403fcfdf93b93782044fd01799241023c50e1591906803435fe9680340a329f94488195f36664d8ee0d24e2b99a5af06a3cf7d6c5b6034d92915879a81ab66577db4900d45e0fdbd86b06b6c69802c84035508005eba5c1af5fd30921a00d5f48ccf98c706c54df6841d3833e8dbdba8fec1b4d93ec41a820d82f43d192c106d45bc7a0f240360ccca349c981b54f71e466fc0d8939ab4092a06d9032e9110a0364f3d849a36c1b7af86fec4b00d34327e11ae206ece9331411f036ed91a86d5b01bcb915a6066a0dc8afea8c2f406fac0ace1a7783762dc7137db81c022e0243d080de4fc2b535a306cb304e5376383819ac65eb1281c5815b49b2c60e0f2872e85f50719c69b8585603860a9f451b401c6e8ed4a257c0e1e548000ba9071f8a234f14f0369a3a2d04dac1cbe61b9af2f80e5796cdae4a107337c647dda0839bf6fa1b565c1ceffada3fd480e923a8eb10c407498c9223ba303ae6191806cf014f8be734cbce0b263d55e37d8059b93e08472a02c967d61b01cc16a1cd50427d00b3cd6abe396305a71f12692f482d67c6ef3f60416929aabe7ba20b703f3354d9a05ace9eec061902ba29880cf1c017122572e74d40b7d0263f828a05cfc91f02b7102e189685dfa90174385ed316b20b9d5d181036305cb16061854482edfb1df54200172e5e867b6940bc0f76ac6d450588a9a6e53d802f237da0b2f4c179f02411cfc60bbcfc9260f4d05ef73e3bf81082f09a1d4f7c2817b6d85529f9e0bcfb4831d6fe05e7072a0d1d802f9c542acc408166cadcd2b4540c1035dab3569060433ac6a9108307d1305f3c9c184c92fb941820c2294bca781f061dd560bce06830945a357b1641888cd2ca67820c2ddb522b2f305cd7e5dcb7ef8314d63d25a820189a8d594da980c58999eb08d50624206f0333f8319452885bac8188f0d32533b40c6a11fa2243206319e3b8712d02ed80ab8817ac19200f234faea0c89d9bd8a05206493239d7ad98329a64bf66f3c1950c127a49ac0cb54bfa956d50665d73630584033477ae39b680182921c1b41080d10730049ccd0689ea25603ce8346015d84f03c1a4a171fa37a60d296c5af84de06953215b09e082350fe4cef5fc1195f3b85821c08da76779d9f704099f315e27b023d60c74b38b811d8a9d88f40008f917968d8170479eb44d46ed823e910ec2f8fc11f6d91dc8ee008fbfa6e4fe9a0481987df6deb823f7bdb3a6de812163acad087c0902cda8d2e510488e90673f3f020fc706a9ebe41258e1b0d1852091f9252e85900496320fe0b85024812856ef58c12569976f898e092095ce15b5804971ed8edfbd0248f1a6d550081263a54a40880092a847b340f6049b15cb644a1821aeff4a4da1412a5b8194d150094feb938bc1f04aa7a63f29f602554df111e41c12b17cc5bf5e8095b65ae2137204aeb78e8716202587b22da0cb412c5675992c5009689c7f3aba204b43b203492102284ff76055dc130ca6ec38676098ae0b13452f04c3cb380fece026376b0cbe9a81314b16f9dad6098eec7ebd09704c733e919e8a0265bfded70dec1332cda54c7f209a328af454ed046f5a321883d8272ae115e0378139fcbbefef1e09d64906f46a104ef7134d29948279060ff0857813df21814c0c609f27d31ac17e05004bab3281682801aaf815708123f44996e9c40a2c2b6cb2e1f051d6edfe71fe828c786c215f54148366f9df7e80a389f005e47b052392360c0c0828fa048b57050149d67c36f4c80a43c7eb4633a04adf483b2867029adbd758e69014ed979a85ec00a6f59be243d7053ac99de01ac829dbf508b774814ee48b3fef980a80c313a37d9053d6138925c182a3246e901ba0131f05cede2ea0ab44af097ad10552c8c9afddf02acbd2fc58f3c1551117545e8a0ab67db2656c7055977da11b4702ad3eafa808d4157188e1a0bca09a7ac393430a0575a035f3bf782b75bc8628d4415d7086c780700adff569fe48e0578540cdb1d702bb3c6a412da015e15f0b6f8c80af981d63a6ed04f05d65118488165a94fe822140b2f010d9c4ec058e93866861c02c80236d01120166011feceec40b2617413eaa8058e76ca43d9f02cbbbc6dc4ea016698ff17b2900b2572030719c0595582b5382202cf546213fc081669d8018a6ac0b2d1b073baa8059fcabb45db502d1615389fc38127f2a37ba19c0b686c00f808205bdab3533b8302dcc151609be016d9bfca7e7380b823d190eb2805c32beb431ed02de22a2ea9038170a4bf1037e00b9ceb546641805c8a4dc5f38602e45004fcf5e017503d82287880ba83855d139205cdbcca437ed02ed4807b4cde813292ab7e14f40be045a80a82005f12b275539302fd2dbbb358a017d7dc3efcdac0be4867402f0605fc2a9e482d502fe67e123421017d1fee0c1e900bf774b4d4c80060531973ad6b02fe59eed83f5017f495b91ce080c0d801c5a34606020deecf94502fed399cdba00181be5ef8b65009ee7d3c8ea6806143edc0d151030dc761159ce8188b0fe15d4b00c303c2d4dc5606190db3320d703119da7088098187849accbe200c357a95560140625dbb82b8920311eddd8e80d8187191f4983fc0c52195bfb874062be1f32ba01031105904af6b814891229d64080c93856827906063d9f2d12b2e031e83c3ee0be81919b160b4abc0c80c1b8c8c10063ca099d261603238ebde7e6f0190c7da25c9080c7bba26ff30006489d04b47aa0323e65365e4d018f41119578080c93f750397a80518fc6670575032efd50ef63201980e787871cc0cd06616fde9e065c863038da8032f0583153cd819a5fcbaa6d200cc3408db9c02066116b34a50e03366ba044ab7819b1b21ca10940cdb9919312d60679d33c5292d033c7fa5f2e87015395dfd333000d3e6fca271d6069b2e5d946ee034bc791cfc6081a8225f3c46340d3c6b9ddecd60698dc60f95130351d4de8164081a8c5c094fbe80d38ec69f0e6e06a808602793b0353f258ea4fb01a7f7ff8a43340b0b3211e446006ca769c2920c035fd6dcb590b01b2b7b0d2df800d9661d47aa2806c24c556005603687190949d801b4ee3abe297c0d9708e4ce33006dac2f5a258d036ed735fe9de01b58655c384940dcb0616604ee0599780e59f2f03807917179ec81c3131332ab180e1de9a7aef5e070e52355b4060387e6b6ed06601c37f382b6cd00e1ff6814aee607111709fb1f003879da79a17281c49a3bf9145c0e226eed3e8ba05e9b8c24d05f0398ef25b5c1981cb71d94648900e5cb3679cbc8072d6fd80a1bf0394e3bcdffe401cb9f2cbc846c0e5b848e6c8260730a32cd1eae0399af7f6a11e81ccd08e54358c0e72f9e6ea78805f67d741a48b03aeb9dbcf81e01d70e4ad390440eb3eff6bde5e075c7c322d4b003acdee63e04681d7551e3399ec0eb8d598d7378075d7502f033a03af4f995db7081d77fadc2ffec0c0183edf4fd40785efb035e4c03c3cdf5f2e9c01e0e0a14295340f0a7e42b5e4e07834ddf88ebe03c1440d4e3a901e124eb560f080f0c57c8a3b3c078a101fa761d03c564c2c9f440192c5fb6a2fb80f657c768ca7a07b489d4b7dbd03d8500fc96ec01ed275a6000e00f636b23782ce07b7882eb824803dadd1a2a97e01eee89acd8b280f73c2a57debc0665dc90d348f03f3de2eaddc481fadd90d6581c0fd2632853bba07ef4235a8b2603f7e26c66b2a01fd4474ce70140fef7a6c4a19c07ffac7f9ea8f0402794aa89f78202f43d4b3da40d947a6247fd0083c65f1cde5b041fdffd81d4c020fc0db598da4108a302a2fac20844bda68600104253cfb3d9480212e5958318a0109a9d55326a80716ac36d8df30439ecea1f78a821d4f7049f62410e375741c8080873f0715d034043a9bed4f334021d3f523ee7fc10f22a51c4214087ac7dda023a039a2d3ab0ba9822b63bbef1af41154b5d2e4c2a08ae926b813440456a5815644b022b8a42a76e181165215358e7808b2ba00c7803045a9f9b9d48a81d8c6afcbbb7811c37941f695e08e04605292ec046fec7a81989023799e0fa58fc11c2c2cf1c18008e4ab9111b8f04730781c641e01e77c59086d6c122d4b5d414460914dff5d3b50048a7791567c88246774b7505fc123795055374e091e390fafc1b0491acb7e21cb81f5db25ed7eb012b1a28deb5ec095834128d54204aeead54e03f82588333ce517412ce7297019d6096d9b6e70fd404bc38ad49b00820e3f866c2bd813661fa32aef809b3fa5f86e8104dd22f119e4982705f89eb36d8138c1137d21e809c8e13ddf97d04e61721a855102236b8005d58c1407e95e991f40a02f85df52ba0501f9ec09e770281a08979bedc1414e0100e9660a10a36bc4d1e047d6ffc214cf8290917b57ae541487a543b7e5e0a46c41e3ba4b0524d800a935b8292ef270248cc149d4700360e20936349001c4a0540c76be5a5682a073e16b9bf41508c8ef9b06e0a88e76958e3305476f1599fa0025428d0d1664c1593f74eff7180ac86f0faecc70565d98fb45c082b38848adc9f815a2e5b7c73ac09b198a33bb410585728f86b4f02c3693cc01d2416280d7aef4180b1d59a4708860594892bd76548286bf58793f2416e1591f0cda80b7658f396fbc05bf880aba92482e2bc34c69d3817293b7e843c40a879d19c62e605ea9474038fe02f68ed2a91b1417c427d9917400bea767d0bebb05fa1b9fb9b6402bf0c6f146fdc1863cbb821fec0c3178ed71a9a061bbc3a0de2103104f3957ff2016cb54d8fbed60c7a649e03c92063fc15a087bc8321f2f230cf001928914d4c1b20bc0ba8f920fc06688ddeaa5da8335bd78bab6e819bb78b2c211a0bd2d1f1a43180690533dd64eb034b25fc4818501a73ba64b5a540d49c120224c7062df3f6d2dc1836917ac4b2d781b5c47af6eb940dbd399b7100a06e6d0f677523033dc5861f90681c4cfd971b9380e34e7b8453ec0724847c0af548363a4d6c337d01d259cb69077e0e98bc47149a107528cecea094037a1246ad0e701dddc68764c7e0efc52812d4d207872a880357c039752f24cc1581eb0dc4c244320f688fc377f0c07bb0cc33536683b49d009cc0701fa2ced3c36ce0fe9e25b2b12a0802cd611efbc03db3fe577b01420db931c8e2d8108a74551702f080b59e93ba9a843ec6db0c2020223922abafc40109bd0158c76f08c23ad18b14b8468e5ee7ee3f823855a2722ea0116853509c7eb0912f5fddde8d84918270a5725023d3e586bc98c12b193a87571b096b44bf5a91e04a2850dba67e426b0cccafb6ae131f5a67704ec09f777df65565850b23bf9d2df028184d5f599ac14ce14b0c871b0a897b54963830540019ef667fc2b4e7a59d45de158bce165e4a00b2180f68c6ce0588cb46921d982dcaf191cbf26172a4f971bbf20b9b7cc9ea0778601c6472e06c030718218515ba18fb97ad458b30ca4ce97436288684cbc6bc350834ae571866c561b1fe041f16990db6e9038c285870d216dcc7a90391c49367900a1d39895a2f2aa0f2a8e16ed58407c228879c33684077428c68fca210d8142dfc7f1101ae0e9235508c91d8f03b200481ef5daa4f8c254c7b25dc026136dbf48659fa0a31abe13a7a44551da558feba22c7f3594d6ecb174a7549c63e30c50bc132e23e8690b986ef10ca382e6fb6bab291e24940d8bfbb106dfca62877e4912950d9b22c85188bdfa669eb2f4d445bbe93d1c966277a5951130c3a8d9f2f7f34903199e07f3
theorem c45 : lev 0x1000031af0c2a2293 9 1460 (full 200 v44) (full 200 v44) v45=true:=by rw [← ShrincsGolfCandidate.Match.Cost.Folded.same]; decide +kernel
end A156.Tilt
end
section
set_option Elab.async false
namespace A156.Tilt
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
open Shp
def J : ℕ → Jn
 | 0=>⟨4,4241,0x11d0bf6df0c6f49d52cdd1b0f924ad3e8,258785235377366,258785235377391,0xfffff14a2eb7f251,0x10000000006c320f3,0x10cdf794fd2a01321,0x145a15a931e51fd1a⟩
 | 1=>⟨4,4357,0x135eb3e5a7a1c4a855688d1baaeb84263,286132572408066,286132572408091,0xffffefbc3a23263f,0x10000000008445674,0x10eabfba5351ce654,0x142591404780cff4b⟩
 | 2=>⟨4,4959,0x11d0bf6df0c6f49d52cdd1b0f924ad3e8,258785235377366,258785235377391,0xfffff14a2eb7f251,0x10000000006c320f3,0x10cdf7b05fa0b2b2c,0x145a15ca5c38e86e1⟩
 | 4=>⟨4,3676,0x135eb3e5a7a1c4a855688d1baaeb84263,286132572408066,286132572408091,0xffffefbc3a23263f,0x10000000008445674,0x105779f7fcc771c5e,0x13762d8afe1f1d9fb⟩
 | 5=>⟨4,3676,0x135eb3e5a7a1c4a855688d1baaeb84263,286132572408066,286132572408091,0xffffefbc3a23263f,0x10000000008445674,0x1060f123b7d112bb7,0x138173574ab224f95⟩
 | _=>⟨4,3676,0x135eb3e5a7a1c4a855688d1baaeb84263,286132572408066,286132572408091,0xffffefbc3a23263f,0x10000000008445674,0x1069d8e73ef4c0ad9,0x138c0e5a5d08031f1⟩
end A156.Tilt
end


