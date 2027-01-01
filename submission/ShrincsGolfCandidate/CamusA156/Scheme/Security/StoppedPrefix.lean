-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Security.OfferFresh
import ShrincsGolfCandidate.CamusA156.Scheme.Security.HardPath
import ShrincsGolfCandidate.CamusA156.Scheme.Security.SupplyCursor
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 22000
set_option maxHeartbeats 600000
set_option maxRecDepth 12000
section
noncomputable section
namespace A156.Early.StoppedPrefix
open A156.Trace A156.Frequency A156.Window A156.Sampling A156.Paid
open A156.Flow A156.Detach A156.Frozen A156.Support A156.Shared
open A156.Early.Weighted A156.Early.Falling
open A156.Early.FlowBridge A156.Early.FrozenO1 A156.Early.FiniteO3 A156.Early.KeyHiding
open scoped Classical
theorem frozen_verifier_noPrf : VerifierNoPrf A156.Frozen.verifier where
 fts_noPrf:=A156.Fts.fts_reads_noPrf
 recover_noPrf p v l ds first top :=
  weaker (A156.Frozen.HT.recover_core p l v ds first top) (fun _=>core_noPrf)
attribute [local irreducible] keygen sign verify signFull generate signer table play
 Detach.background retained after scan attempt stage search
 A156.Frozen.verifier A156.Frozen.Wire.pack
abbrev wirePack : Packer:=A156.Frozen.Wire.pack
abbrev concreteVerifier : Verifier:=A156.Frozen.verifier
abbrev concreteCtrl : Signer Material:=ctrlSigner wirePack
abbrev concreteGame {R : Type} (sk : Secret) (adv : Key→ Adv R) : Job R :=
  compileGame wirePack sk concreteVerifier adv
abbrev concreteMsgs {R : Type} (sk : Secret) (g : World) (adv : Key→ Adv R) : List Message :=
  gameMsgs wirePack sk concreteVerifier g adv
abbrev concreteDirectLog {R : Type} (sk : Secret) (g : World) (adv : Key→ Adv R) : A156.Paid.Log :=
  gameDirectLog wirePack sk concreteVerifier g adv
abbrev concreteVerifyLog {R : Type} (sk : Secret) (g : World) (adv : Key→ Adv R) : A156.Paid.Log :=
  gameVerifyLog wirePack sk concreteVerifier g adv
def truncate {Q V R : Type} : Nat→ Plan Q V R→ Plan Q V (Option R)
  | _,.done r => .done (some r)
  | 0,.ask _ _ => .done none
  | n + 1,.ask q k => .ask q fun a=>truncate n (k a)
theorem play_truncate_fst {Q V R : Type} (n : Nat) (h : Q→ V) (p : Plan Q V R) :
    (play h (truncate n p)).1=playPrefix n h p:=by
  induction p generalizing n with
  | done r =>
    simp [truncate,play,playPrefix]
  | ask q k ih =>
    cases n with
    | zero =>
      simp [truncate,play,playPrefix]
    | succ n =>
      simp only [truncate,play,playPrefix]
      exact congrArg (List.cons (q,h q)) (ih (h q) n)
theorem playPrefix_eq_take {Q V R : Type} (n : Nat) (h : Q→ V) (p : Plan Q V R) :
    playPrefix n h p=(play h p).1.take n:=by
  induction p generalizing n with
  | done r =>
    simp [playPrefix,play]
  | ask q k ih =>
    cases n with
    | zero =>
      simp [playPrefix,play]
    | succ n =>
      simp only [playPrefix,play,List.take_succ_cons]
      exact congrArg (List.cons (q,h q)) (ih (h q) n)
theorem truncate_log_eq_take {Q V R : Type} (n : Nat) (h : Q→ V) (p : Plan Q V R) :
    (play h (truncate n p)).1=(play h p).1.take n :=
  (play_truncate_fst n h p).trans (playPrefix_eq_take n h p)
theorem truncate_preserves_short {Q V R : Type} (n : Nat) (h : Q→ V) (p : Plan Q V R)
    (hshort : (play h p).1.length ≤ n) :
    play h (truncate n p)=((play h p).1,some (play h p).2):=by
  induction p generalizing n with
  | done r =>
    simp [truncate,play]
  | ask q k ih =>
    cases n with
    | zero =>
      simp [play] at hshort
    | succ n =>
      simp only [play,List.length_cons] at hshort
      have hsub : (play h (k (h q))).1.length ≤ n:=by omega
      have hih:=ih (h q) n hsub
      simp only [truncate,play]
      rw [hih]
theorem truncate_none_of_gt {Q V R : Type} (n : Nat) (h : Q→ V) (p : Plan Q V R)
    (hgt : n < (play h p).1.length) :
    (play h (truncate n p)).2=none:=by
  induction p generalizing n with
  | done r =>
    simp [play] at hgt
  | ask q k ih =>
    cases n with
    | zero =>
      simp [truncate,play]
    | succ n =>
      simp only [play,List.length_cons] at hgt
      simp only [truncate,play]
      exact ih (h q) n (by omega)
theorem truncate_isSome_iff {Q V R : Type} (n : Nat) (h : Q→ V) (p : Plan Q V R) :
    (play h (truncate n p)).2.isSome=true ↔ (play h p).1.length ≤ n:=by
  by_cases hle : (play h p).1.length ≤ n
  · rw [truncate_preserves_short n h p hle]
    simp [hle]
  · have hgt : n < (play h p).1.length := by omega
    rw [truncate_none_of_gt n h p hgt]
    simp [hle]
def stoppedDomain {R : Type} (seed : Key) (adv : Key→ Adv R) (Q_budget : Nat) : List Query :=
  A156.Support.union (n:=128) fun k =>
    A156.Shared.cells wirePack (mkSecret seed k) concreteVerifier ++
      sites (truncate Q_budget (concreteGame (mkSecret seed k) adv))
def stoppedWorlds {R : Type} (seed : Key) (z : World) (adv : Key→ Adv R) (Q_budget : Nat) :
    List World :=
  allTables z (stoppedDomain seed adv Q_budget)
theorem stoppedWorlds_nonempty {R : Type} (seed : Key) (z : World) (adv : Key→ Adv R)
    (Q_budget : Nat) :
    0 < (stoppedWorlds seed z adv Q_budget).length :=
  not_empty z _
theorem stoppedWorlds_prod_nonempty {R : Type} (seed : Key) (z : World) (adv : Key→ Adv R)
    (Q_budget : Nat) :
    0 < (prodList (stoppedWorlds seed z adv Q_budget) (A156.Support.words 128)).length:=by
  rw [prodList_length,words_length]
  exact Nat.mul_pos (stoppedWorlds_nonempty seed z adv Q_budget) (Nat.pow_pos (by decide : 0 < 2))
theorem one_block_in_stoppedDomain {R : Type} (seed : Key) (adv : Key→ Adv R) (Q_budget : Nat)
    (v : BitVec 512) :
    (⟨0,v⟩ : Query) ∈ stoppedDomain seed adv Q_budget :=
  part (n:=128) _ 0#128
    (List.mem_append.mpr (.inl (one_block_in_cells wirePack (mkSecret seed 0#128) concreteVerifier v)))
theorem secretMsg_in_stoppedDomain {R : Type} (seed : Key) (adv : Key→ Adv R) (Q_budget : Nat)
    (k : Key) (m : Message) :
    secretMsg k m ∈ stoppedDomain seed adv Q_budget :=
  one_block_in_stoppedDomain seed adv Q_budget _
theorem hashMsg_in_stoppedDomain {R : Type} (seed : Key) (adv : Key→ Adv R) (Q_budget : Nat)
    (r : Salt) (m : Message) :
    hashMsg r m ∈ stoppedDomain seed adv Q_budget :=
  one_block_in_stoppedDomain seed adv Q_budget _
theorem stoppedWorlds_preserves_prefix {R : Type} (seed : Key) (z : World) (adv : Key→ Adv R)
    (Q_budget : Nat) (k : Key) (g : World) :
    let h:=restrict z (stoppedDomain seed adv Q_budget) g
    let sk:=mkSecret seed k
    h ∈ stoppedWorlds seed z adv Q_budget ∧
    play h (truncate Q_budget (concreteGame sk adv)) =
      play g (truncate Q_budget (concreteGame sk adv)) ∧
    play h (Frozen.generate sk)=play g (Frozen.generate sk) ∧
    (∀ m,play h (Frozen.signFull wirePack sk m)=play g (Frozen.signFull wirePack sk m)) ∧
    (∀ pk m v,play h (verify concreteVerifier pk m v)=play g (verify concreteVerifier pk m v)):=by
  refine ⟨present z _ g,
          preserved z _ g _ (fun _ hx=>part (n:=128) _ k (List.mem_append.mpr (.inr hx))),
          preserved z _ g _ (fun _ hx=>part (n:=128) _ k
            (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_append.mpr (.inl hx))))))),
          fun m=>preserved z _ g _ (fun _ hx=>part (n:=128) _ k
            (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr
              (part (fun t=>sites (Frozen.signFull wirePack (mkSecret seed k) t)) m hx)))))))),
          fun pk m v=>preserved z _ g _ (fun _ hx=>part (n:=128) _ k
            (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (verify_domain _ _ _ pk m v hx))))))⟩
private theorem adv_logs_eq_of_agree {R : Type} (pack : Packer) (sk : Secret) (u : Verifier)
    {h g : World} (a : Adv R)
    (hagree : ∀ q ∈ (play g (compileAdv pack sk u a)).1.map Prod.fst,h q=g q) :
    advMsgs pack sk u h a=advMsgs pack sk u g a ∧
    advDirectLog pack sk u h a=advDirectLog pack sk u g a ∧
    advVerifyLog pack sk u h a=advVerifyLog pack sk u g a:=by
  induction a with
  | done _=>exact ⟨rfl,rfl,rfl⟩
  | askDirect q cont ih =>
    have hq : h q=g q:=hagree q (by simp [compileAdv,play])
    have hrest : ∀ x ∈ (play g (compileAdv pack sk u (cont (g q)))).1.map Prod.fst,h x=g x :=
      fun x hx=>hagree x (by simp [compileAdv,play,hx])
    obtain ⟨hm,hd,hv⟩:=ih (g q) hrest
    simp only [advMsgs,advDirectLog,advVerifyLog,hq]
    exact ⟨hm,congrArg _ hd,hv⟩
  | askSign m cont ih =>
    have hs_ag : ∀ x ∈ (play g (Frozen.signFull pack sk m)).1.map Prod.fst,h x=g x :=
      fun x hx=>hagree x (by simp [compileAdv,play_link,hx])
    have hs_eq : play h (Frozen.signFull pack sk m)=play g (Frozen.signFull pack sk m) :=
      (play_eq_iff _ g h).mpr hs_ag
    have hs_res : (play h (Frozen.signFull pack sk m)).2=(play g (Frozen.signFull pack sk m)).2 :=
      congrArg Prod.snd hs_eq
    have hrest : ∀ x ∈ (play g (compileAdv pack sk u (cont (play g (Frozen.signFull pack sk m)).2))).1.map Prod.fst,
        h x=g x :=
      fun x hx=>hagree x (by simp [compileAdv,play_link,hx])
    obtain ⟨hm,hd,hv⟩:=ih _ hrest
    simp only [advMsgs,advDirectLog,advVerifyLog,hs_res]
    exact ⟨congrArg _ hm,hd,hv⟩
  | askVerify pk m sig cont ih =>
    have hv_ag : ∀ x ∈ (play g (verify u pk m sig)).1.map Prod.fst,h x=g x :=
      fun x hx=>hagree x (by simp [compileAdv,play_link,hx])
    have hv_eq : play h (verify u pk m sig)=play g (verify u pk m sig) :=
      (play_eq_iff _ g h).mpr hv_ag
    have hv_log : (play h (verify u pk m sig)).1=(play g (verify u pk m sig)).1 :=
      congrArg Prod.fst hv_eq
    have hv_res : (play h (verify u pk m sig)).2=(play g (verify u pk m sig)).2 :=
      congrArg Prod.snd hv_eq
    have hrest : ∀ x ∈ (play g (compileAdv pack sk u (cont (play g (verify u pk m sig)).2))).1.map Prod.fst,
        h x=g x :=
      fun x hx=>hagree x (by simp [compileAdv,play_link,hx])
    obtain ⟨hm,hd,hv⟩:=ih _ hrest
    simp only [advMsgs,advDirectLog,advVerifyLog,hv_log,hv_res]
    exact ⟨hm,hd,congrArg _ hv⟩
theorem stoppedWorlds_preserves_short {R : Type} (seed : Key) (z : World) (adv : Key→ Adv R)
    (Q_budget : Nat) (k : Key) (g : World) :
    let h:=restrict z (stoppedDomain seed adv Q_budget) g
    let sk:=mkSecret seed k
    ((play h (concreteGame sk adv)).1.length ≤ Q_budget ↔
      (play g (concreteGame sk adv)).1.length ≤ Q_budget) ∧
    ((play g (concreteGame sk adv)).1.length ≤ Q_budget→
      play h (concreteGame sk adv)=play g (concreteGame sk adv) ∧
      concreteMsgs sk h adv=concreteMsgs sk g adv ∧
      concreteDirectLog sk h adv=concreteDirectLog sk g adv ∧
      concreteVerifyLog sk h adv=concreteVerifyLog sk g adv):=by
  intro h sk
  have hpre:=(stoppedWorlds_preserves_prefix seed z adv Q_budget k g).2.1
  have hiff : (play h (concreteGame sk adv)).1.length ≤ Q_budget ↔
      (play g (concreteGame sk adv)).1.length ≤ Q_budget:=by
    rw [← truncate_isSome_iff Q_budget h,← truncate_isSome_iff Q_budget g,hpre]
  refine ⟨hiff,fun hshort => ?_⟩
  have hshort_h : (play h (concreteGame sk adv)).1.length ≤ Q_budget:=hiff.mpr hshort
  have htr_h:=truncate_preserves_short Q_budget h (concreteGame sk adv) hshort_h
  have htr_g:=truncate_preserves_short Q_budget g (concreteGame sk adv) hshort
  have hpair : ((play h (concreteGame sk adv)).1,some (play h (concreteGame sk adv)).2) =
      ((play g (concreteGame sk adv)).1,some (play g (concreteGame sk adv)).2):=by
    rw [← htr_h,← htr_g,hpre]
  obtain ⟨hlog,hopt⟩:=Prod.mk.inj hpair
  have hplay : play h (concreteGame sk adv)=play g (concreteGame sk adv) :=
    Prod.ext hlog (Option.some.inj hopt)
  have hagree : ∀ q ∈ (play g (concreteGame sk adv)).1.map Prod.fst,h q=g q :=
    (play_eq_iff _ g h).mp hplay
  have hgen_eq:=(stoppedWorlds_preserves_prefix seed z adv Q_budget k g).2.2.1
  have hpk : (play h (Frozen.generate sk)).2=(play g (Frozen.generate sk)).2 :=
    congrArg Prod.snd hgen_eq
  have hadv_ag : ∀ q ∈ (play g (compileAdv wirePack sk concreteVerifier
      (adv (play g (Frozen.generate sk)).2))).1.map Prod.fst,h q=g q:=by
    intro q hq
    apply hagree
    unfold concreteGame compileGame
    rw [play_link,List.map_append,List.mem_append]
    exact Or.inr hq
  obtain ⟨hm,hd,hv⟩:=adv_logs_eq_of_agree wirePack sk concreteVerifier _ hadv_ag
  refine ⟨hplay,?_,?_,?_⟩
  · unfold concreteMsgs gameMsgs; rw [hpk]; exact hm
  · unfold concreteDirectLog gameDirectLog; rw [hpk]; exact hd
  · unfold concreteVerifyLog gameVerifyLog; rw [hpk]; exact hv
attribute [local irreducible] stoppedDomain
end A156.Early.StoppedPrefix
end
end
section
noncomputable section
namespace A156.Early.PaxInterface
open A156.Trace A156.Frequency A156.Window A156.Sampling A156.Paid
open A156.Flow A156.Detach A156.Frozen A156.Support A156.Shared
open A156.Early.Weighted A156.Early.Falling
open A156.Early.FlowBridge A156.Early.FrozenO1 A156.Early.FiniteO3 A156.Early.KeyHiding
open A156.Early.StoppedPrefix
open scoped Classical
attribute [local irreducible] keygen sign verify signFull generate signer table play
 Detach.background retained after scan attempt stage search
 A156.Frozen.verifier A156.Frozen.Wire.pack
def FrozenSheetSlice (seed : Key) (y : Target) (M : Mask) (g : World) : Prop :=
 let bg:=Detach.background concreteCtrl (mkSecret seed 0#128) g
 HasSheet bg∧(Detach.pick bg).target=y∧keep (Detach.pick bg).gates=M
private theorem fits_reinitial_slice {bg₁ bg₂ : Background} {b : Sheet}
    (htab : bg₁.tab=bg₂.tab) (hver : bg₁.verdict=bg₂.verdict) (hf : Fits bg₁ b) :
    Fits bg₂ ⟨b.target,b.gates,bg₂.initial⟩:=by
  obtain ⟨rows,t,h1,h2,_,h4⟩:=hf
  exact ⟨rows,t,htab ▸ h1,h2,rfl,hver ▸ h4⟩
private theorem sheetSlice_core_iff {bg₁ bg₂ : Background} (y : Target) (M : Mask)
    (htab : bg₁.tab=bg₂.tab) (hver : bg₁.verdict=bg₂.verdict) :
    (HasSheet bg₁ ∧ (Detach.pick bg₁).target=y∧keep (Detach.pick bg₁).gates=M) ↔
    (HasSheet bg₂ ∧ (Detach.pick bg₂).target=y∧keep (Detach.pick bg₂).gates=M):=by
  have hiff : HasSheet bg₁ ↔ HasSheet bg₂ := by
    constructor
    · rintro ⟨b,hb⟩
      exact ⟨⟨b.target,b.gates,bg₂.initial⟩,fits_reinitial_slice htab hver hb⟩
    · rintro ⟨b,hb⟩
      exact ⟨⟨b.target,b.gates,bg₁.initial⟩,fits_reinitial_slice htab.symm hver.symm hb⟩
  constructor
  · rintro ⟨h1,htar,hkeep⟩
    have h2 : HasSheet bg₂ := hiff.mp h1
    have fp1' : Fits bg₂ ⟨(Detach.pick bg₁).target, (Detach.pick bg₁).gates, bg₂.initial⟩ :=
      fits_reinitial_slice htab hver (pick_fits h1)
    have uniq := sheet_unique fp1' (pick_fits h2)
    exact ⟨h2,uniq.1.symm.trans htar,uniq.2.2.2.symm.trans hkeep⟩
  · rintro ⟨h2,htar,hkeep⟩
    have h1 : HasSheet bg₁ := hiff.mpr h2
    have fp2' : Fits bg₁ ⟨(Detach.pick bg₂).target, (Detach.pick bg₂).gates, bg₁.initial⟩ :=
      fits_reinitial_slice htab.symm hver.symm (pick_fits h2)
    have uniq := sheet_unique fp2' (pick_fits h1)
    exact ⟨h1,uniq.1.symm.trans htar,uniq.2.2.2.symm.trans hkeep⟩
theorem frozenSheetSlice_invar_noPrf (seed : Key) (y : Target) (M : Mask)
  {g h : World} (off : SameNoPrf g h) :
  FrozenSheetSlice seed y M g ↔ FrozenSheetSlice seed y M h:=by
 obtain ⟨htab,hver⟩ :=
  background_core_invar_noPrf (Frozen.prfPolicy (Frozen.renderWith wirePack default) (mkSecret seed 0#128)) off
 exact sheetSlice_core_iff y M htab hver
end A156.Early.PaxInterface
end
end
section
noncomputable section
namespace A156.Early.LoggedForgery
open A156.Trace A156.Frequency A156.Window A156.Sampling A156.Paid
open A156.Flow A156.Detach A156.Frozen A156.Support A156.Shared
open A156.Early.Weighted A156.Early.Falling
open A156.Early.FlowBridge A156.Early.FrozenO1 A156.Early.FiniteO3 A156.Early.KeyHiding
open A156.Early.StoppedPrefix A156.Early.PaxInterface
open scoped Classical
attribute [local irreducible] keygen sign verify signFull generate signer table play
 Detach.background retained after scan attempt stage search
 A156.Frozen.verifier A156.Frozen.Wire.pack stoppedDomain
 A156.Codec.encode A156.Codec.decode A156.Codec.encodeBytes A156.Codec.decodeBytes
 A156.Codec.emit A156.Codec.load A156.Frozen.Wire.value A156.Frozen.Wire.raw
 A156.Flow.inspectBytes A156.Flow.joined A156.Flow.validTop
private theorem play_done_eq {A : Type} (h : World) (a : A) : play h (.done a)=([],a):=by
  unfold play; rfl
private theorem play_ask_eq {A : Type} (h : World) (q : Query) (k : Answer→ Job A) :
    play h (.ask q k)=((q,h q) :: (play h (k (h q))).1,(play h (k (h q))).2):=by
  conv=>lhs; unfold play
inductive SignAdv where
 | done (out : Option (Message × Signature))
 | askHash (q : Query) (k : Answer→ SignAdv)
 | askSign (m : Message) (k : Option Signature→ SignAdv)
abbrev SignLog:=List (Message × Option Signature)
def WithinLifetime (slog : SignLog) : Prop :=
 slog.length ≤ A156.Paid.lifetime
def LogContains (slog : SignLog) (m : Message) (sig : Signature) : Prop :=
 ∃ entry ∈ slog,entry.1=m∧entry.2=some sig
structure LoggedOutcome where
 pk : Key
 signLog : SignLog
 submitted : Option (Message × Signature)
 verified : Bool
 won : Bool
def interactJob (sk : Secret) : SignAdv→ Job (Option (Message × Signature) × SignLog)
 | .done out => .done (out,[])
 | .askHash q cont => .ask q fun ans=>interactJob sk (cont ans)
 | .askSign m cont =>
   link (Frozen.signFull wirePack sk m) fun out =>
    link (interactJob sk (cont out)) fun res =>
     .done (res.1,(m,out) :: res.2)
def checkForgeryJob (pk : Key) (slog : SignLog) : Option (Message × Signature)→ Job LoggedOutcome
 | none => .done ⟨pk,slog,none,false,false⟩
 | some (m,sig) =>
   link (verify concreteVerifier pk m sig) fun ok =>
    .done ⟨pk,slog,some (m,sig),ok,
     decide (WithinLifetime slog) && ok && decide (¬ LogContains slog m sig)⟩
theorem checkForgeryJob_none (pk : Key) (slog : SignLog) :
  checkForgeryJob pk slog none = .done ⟨pk,slog,none,false,false⟩:=rfl
theorem checkForgeryJob_some (pk : Key) (slog : SignLog) (m : Message) (sig : Signature) :
  checkForgeryJob pk slog (some (m,sig)) =
   link (verify concreteVerifier pk m sig) fun ok =>
    .done ⟨pk,slog,some (m,sig),ok,
     decide (WithinLifetime slog) && ok && decide (¬ LogContains slog m sig)⟩:=rfl
def loggedGameJob (sk : Secret) (A : Key→ SignAdv) : Job LoggedOutcome :=
 link (Frozen.generate sk) fun pk =>
  link (interactJob sk (A pk)) fun res =>
   checkForgeryJob pk res.2 res.1
def LoggedWinInBudget (seed : Key) (A : Key→ SignAdv) (Q_budget : Nat) (p : World × Key) : Prop :=
 let sk:=mkSecret seed p.2
 let run:=play p.1 (loggedGameJob sk A)
 run.2.won=true∧run.1.length ≤ Q_budget
private theorem checkForgery_fields (h : World) (pk : Key) (slog : SignLog)
  (out : Option (Message × Signature)) :
  (play h (checkForgeryJob pk slog out)).2.pk=pk ∧
  (play h (checkForgeryJob pk slog out)).2.signLog=slog ∧
  (play h (checkForgeryJob pk slog out)).2.submitted=out:=by
 cases out with
 | none =>
  rw [checkForgeryJob_none,done_result]
  exact ⟨rfl,rfl,rfl⟩
 | some pair =>
  rcases pair with ⟨m,sig⟩
  rw [checkForgeryJob_some,link_result,done_result]
  exact ⟨rfl,rfl,rfl⟩
theorem loggedGame_pk (sk : Secret) (h : World) (A : Key→ SignAdv) :
  (play h (loggedGameJob sk A)).2.pk=(play h (Frozen.generate sk)).2:=by
 unfold loggedGameJob
 rw [link_result,link_result]
 exact (checkForgery_fields h _ _ _).1
theorem loggedGame_signLog (sk : Secret) (h : World) (A : Key→ SignAdv) :
  (play h (loggedGameJob sk A)).2.signLog =
   (play h (interactJob sk (A (play h (Frozen.generate sk)).2))).2.2:=by
 unfold loggedGameJob
 rw [link_result,link_result]
 exact (checkForgery_fields h _ _ _).2.1
theorem loggedGame_submitted (sk : Secret) (h : World) (A : Key→ SignAdv) :
  (play h (loggedGameJob sk A)).2.submitted =
   (play h (interactJob sk (A (play h (Frozen.generate sk)).2))).2.1:=by
 unfold loggedGameJob
 rw [link_result,link_result]
 exact (checkForgery_fields h _ _ _).2.2
theorem loggedGame_none_no_verify (sk : Secret) (h : World) (A : Key→ SignAdv)
  (hnone : (play h (interactJob sk (A (play h (Frozen.generate sk)).2))).2.1=none) :
  let pk:=(play h (Frozen.generate sk)).2
  let inter:=play h (interactJob sk (A pk))
  play h (loggedGameJob sk A) =
   ((play h (Frozen.generate sk)).1 ++ inter.1,⟨pk,inter.2.2,none,false,false⟩):=by
 intro pk inter
 unfold loggedGameJob
 rw [play_link]
 dsimp only
 rw [play_link]
 dsimp only
 change ((play h (Frozen.generate sk)).1 ++ (inter.1 ++
   (play h (checkForgeryJob pk inter.2.2 inter.2.1)).1),
  (play h (checkForgeryJob pk inter.2.2 inter.2.1)).2)=_
 rw [hnone,checkForgeryJob_none,play_done_eq,List.append_nil]
theorem loggedGame_some_verify (sk : Secret) (h : World) (A : Key→ SignAdv)
   (m : Message) (sig : Signature)
   (hsome : (play h (interactJob sk (A (play h (Frozen.generate sk)).2))).2.1=some (m,sig)) :
   let pk:=(play h (Frozen.generate sk)).2
   let inter:=play h (interactJob sk (A pk))
   let ver:=play h (verify concreteVerifier pk m sig)
   let won:=decide (WithinLifetime inter.2.2) && ver.2 && decide (¬ LogContains inter.2.2 m sig)
   play h (loggedGameJob sk A) =
     ((play h (Frozen.generate sk)).1 ++ inter.1 ++ ver.1,
      ⟨pk,inter.2.2,some (m,sig),ver.2,won⟩):=by
 intro pk inter ver won
 unfold loggedGameJob
 rw [play_link]
 dsimp only
 rw [play_link]
 dsimp only
 change ((play h (Frozen.generate sk)).1 ++ (inter.1 ++
     (play h (checkForgeryJob pk inter.2.2 inter.2.1)).1),
   (play h (checkForgeryJob pk inter.2.2 inter.2.1)).2)=_
 rw [hsome,checkForgeryJob_some,play_link]
 dsimp only
 change ((play h (Frozen.generate sk)).1 ++ (inter.1 ++ (ver.1 ++ (play h (.done _)).1)),
   (play h (.done _)).2)=_
 rw [play_done_eq,List.append_nil,List.append_assoc]
theorem loggedGame_won_iff (sk : Secret) (h : World) (A : Key→ SignAdv) :
   let run:=play h (loggedGameJob sk A)
   let pk:=(play h (Frozen.generate sk)).2
   run.2.won=true ↔
     WithinLifetime run.2.signLog ∧
     ∃ m sig,
       run.2.submitted=some (m,sig) ∧
       (play h (verify concreteVerifier pk m sig)).2=true ∧
       ¬ LogContains run.2.signLog m sig:=by
 intro run pk
 cases hsub : (play h (interactJob sk (A pk))).2.1 with
 | none =>
   have heq:=loggedGame_none_no_verify sk h A hsub
   dsimp only at heq
   have hrun : run=((play h (Frozen.generate sk)).1 ++ (play h (interactJob sk (A pk))).1,
       ⟨pk,(play h (interactJob sk (A pk))).2.2,none,false,false⟩):=heq
   rw [hrun]
   simp
 | some pair =>
   rcases pair with ⟨m,sig⟩
   have heq:=loggedGame_some_verify sk h A m sig hsub
   dsimp only at heq
   have hrun : run =
       ((play h (Frozen.generate sk)).1 ++ (play h (interactJob sk (A pk))).1 ++
         (play h (verify concreteVerifier pk m sig)).1,
        ⟨pk,(play h (interactJob sk (A pk))).2.2,some (m,sig),
         (play h (verify concreteVerifier pk m sig)).2,
         decide (WithinLifetime (play h (interactJob sk (A pk))).2.2) &&
           (play h (verify concreteVerifier pk m sig)).2 &&
           decide (¬ LogContains (play h (interactJob sk (A pk))).2.2 m sig)⟩):=heq
   rw [hrun]
   dsimp only
   constructor
   · intro hwon
     simp only [Bool.and_eq_true,decide_eq_true_eq] at hwon
     exact ⟨hwon.1.1,m,sig,rfl,hwon.1.2,hwon.2⟩
   · rintro ⟨hlife,m',sig',hopt,hver,hfresh⟩
     obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj hopt)
     simp only [decide_eq_true hlife,hver,decide_eq_true hfresh,Bool.and_self]
def embedSignAdv (pk : Key) : SignAdv→ SignLog→ Adv LoggedOutcome
 | .done none,revLog =>
   .done ⟨pk,revLog.reverse,none,false,false⟩
 | .done (some (m,sig)),revLog =>
   let slog:=revLog.reverse
   .askVerify pk m sig fun ok =>
    let won:=decide (WithinLifetime slog) && ok && decide (¬ LogContains slog m sig)
    .done ⟨pk,slog,some (m,sig),ok,won⟩
 | .askHash q cont,revLog =>
   .askDirect q fun ans=>embedSignAdv pk (cont ans) revLog
 | .askSign m cont,revLog =>
   .askSign m fun out=>embedSignAdv pk (cont out) ((m,out) :: revLog)
def embedGameAdv (A : Key→ SignAdv) : Key→ Adv LoggedOutcome :=
 fun pk=>embedSignAdv pk (A pk) []
private theorem embedSignAdv_play_eq (sk : Secret) (pk : Key) (h : World)
   (a : SignAdv) (revLog : SignLog) :
   play h (compileAdv wirePack sk concreteVerifier (embedSignAdv pk a revLog)) =
     play h (link (interactJob sk a) fun res =>
       checkForgeryJob pk (revLog.reverse ++ res.2) res.1):=by
 induction a generalizing revLog with
 | done out =>
   cases out with
   | none =>
     simp only [embedSignAdv,compileAdv,interactJob,play_link,play_done_eq,
                List.append_nil,checkForgeryJob]
   | some pair =>
     rcases pair with ⟨m,sig⟩
     simp only [embedSignAdv,compileAdv,interactJob,play_link,play_done_eq,
                List.nil_append,List.append_nil,checkForgeryJob]
 | askHash q cont ih =>
   simp only [embedSignAdv,compileAdv,interactJob]
   have hlink : link (.ask q fun ans=>interactJob sk (cont ans))
       (fun res=>checkForgeryJob pk (revLog.reverse ++ res.2) res.1) =
       .ask q fun ans=>link (interactJob sk (cont ans))
         (fun res=>checkForgeryJob pk (revLog.reverse ++ res.2) res.1):=rfl
   rw [hlink,play_ask_eq,play_ask_eq,ih (h q) revLog]
 | askSign m cont ih =>
   simp only [embedSignAdv,compileAdv,interactJob]
   rw [play_link,play_link]
   dsimp only
   rw [play_link]
   dsimp only
   rw [ih (play h (Frozen.signFull wirePack sk m)).2 ((m,(play h (Frozen.signFull wirePack sk m)).2) :: revLog)]
   rw [play_link]
   dsimp only
   rw [play_link]
   dsimp only
   have hrev : ((m,(play h (Frozen.signFull wirePack sk m)).2) :: revLog).reverse ++
       (play h (interactJob sk (cont (play h (Frozen.signFull wirePack sk m)).2))).2.2 =
     revLog.reverse ++ ((m,(play h (Frozen.signFull wirePack sk m)).2) ::
       (play h (interactJob sk (cont (play h (Frozen.signFull wirePack sk m)).2))).2.2):=by
     rw [List.reverse_cons,List.append_assoc,List.singleton_append]
   rw [play_done_eq,List.append_nil,hrev,List.append_assoc]
theorem loggedGame_eq_concreteGame (sk : Secret) (h : World) (A : Key→ SignAdv) :
  play h (loggedGameJob sk A)=play h (concreteGame sk (embedGameAdv A)):=by
 unfold loggedGameJob concreteGame compileGame embedGameAdv
 rw [play_link,play_link]
 dsimp only
 have heq:=embedSignAdv_play_eq sk (play h (Frozen.generate sk)).2 h
  (A (play h (Frozen.generate sk)).2) []
 simp only [List.reverse_nil,List.nil_append] at heq
 rw [heq]
theorem loggedGame_log_eq_concreteGame (sk : Secret) (h : World) (A : Key→ SignAdv) :
  (play h (loggedGameJob sk A)).1=(play h (concreteGame sk (embedGameAdv A))).1 :=
 congrArg Prod.fst (loggedGame_eq_concreteGame sk h A)
theorem loggedGame_truncate_eq_concreteGame (sk : Secret) (h : World) (A : Key→ SignAdv)
   (Q_budget : Nat) :
   play h (truncate Q_budget (loggedGameJob sk A)) =
     play h (truncate Q_budget (concreteGame sk (embedGameAdv A))):=by
 by_cases hle : (play h (loggedGameJob sk A)).1.length ≤ Q_budget
 · have hle' : (play h (concreteGame sk (embedGameAdv A))).1.length ≤ Q_budget := by
     rwa [← loggedGame_log_eq_concreteGame sk h A]
   rw [truncate_preserves_short Q_budget h _ hle,
       truncate_preserves_short Q_budget h _ hle',
       loggedGame_eq_concreteGame sk h A]
 · have hgt : Q_budget < (play h (loggedGameJob sk A)).1.length := by omega
   have hgt' : Q_budget < (play h (concreteGame sk (embedGameAdv A))).1.length := by
     rwa [← loggedGame_log_eq_concreteGame sk h A]
   apply Prod.ext
   · rw [truncate_log_eq_take,truncate_log_eq_take,loggedGame_log_eq_concreteGame sk h A]
   · rw [truncate_none_of_gt Q_budget h _ hgt,truncate_none_of_gt Q_budget h _ hgt']
abbrev loggedDomain (seed : Key) (A : Key→ SignAdv) (Q_budget : Nat) : List Query :=
 stoppedDomain seed (embedGameAdv A) Q_budget
abbrev loggedWorlds (seed : Key) (z : World) (A : Key→ SignAdv) (Q_budget : Nat) : List World :=
 stoppedWorlds seed z (embedGameAdv A) Q_budget
theorem loggedWorlds_nonempty (seed : Key) (z : World) (A : Key→ SignAdv) (Q_budget : Nat) :
  0 < (loggedWorlds seed z A Q_budget).length :=
 stoppedWorlds_nonempty seed z (embedGameAdv A) Q_budget
theorem loggedWorlds_prod_nonempty (seed : Key) (z : World) (A : Key→ SignAdv) (Q_budget : Nat) :
  0 < (prodList (loggedWorlds seed z A Q_budget) (A156.Support.words 128)).length :=
 stoppedWorlds_prod_nonempty seed z (embedGameAdv A) Q_budget
theorem loggedWorlds_preserves_game (seed : Key) (z : World) (A : Key→ SignAdv)
   (Q_budget : Nat) (k : Key) (g : World) :
   let h:=restrict z (loggedDomain seed A Q_budget) g
   let sk:=mkSecret seed k
   h ∈ loggedWorlds seed z A Q_budget ∧
   play h (truncate Q_budget (loggedGameJob sk A)) =
     play g (truncate Q_budget (loggedGameJob sk A)) ∧
   ((play h (loggedGameJob sk A)).1.length ≤ Q_budget ↔
     (play g (loggedGameJob sk A)).1.length ≤ Q_budget) ∧
   ((play g (loggedGameJob sk A)).1.length ≤ Q_budget→
     play h (loggedGameJob sk A)=play g (loggedGameJob sk A)) ∧
   (LoggedWinInBudget seed A Q_budget (h,k) ↔ LoggedWinInBudget seed A Q_budget (g,k)):=by
 intro h sk
 have hpre:=stoppedWorlds_preserves_prefix seed z (embedGameAdv A) Q_budget k g
 have hsh:=stoppedWorlds_preserves_short seed z (embedGameAdv A) Q_budget k g
 have hmem : h ∈ loggedWorlds seed z A Q_budget:=hpre.1
 have htr : play h (truncate Q_budget (loggedGameJob sk A)) =
     play g (truncate Q_budget (loggedGameJob sk A)):=by
   rw [loggedGame_truncate_eq_concreteGame,loggedGame_truncate_eq_concreteGame]
   exact hpre.2.1
 have hlen_iff : (play h (loggedGameJob sk A)).1.length ≤ Q_budget ↔
     (play g (loggedGameJob sk A)).1.length ≤ Q_budget:=by
   rw [loggedGame_log_eq_concreteGame,loggedGame_log_eq_concreteGame]
   exact hsh.1
 have hshort_eq : (play g (loggedGameJob sk A)).1.length ≤ Q_budget→
     play h (loggedGameJob sk A)=play g (loggedGameJob sk A):=by
   intro hle
   rw [loggedGame_eq_concreteGame,loggedGame_eq_concreteGame]
   have hle' : (play g (concreteGame sk (embedGameAdv A))).1.length ≤ Q_budget := by
     rwa [← loggedGame_log_eq_concreteGame]
   exact (hsh.2 hle').1
 refine ⟨hmem,htr,hlen_iff,hshort_eq,?_⟩
 constructor
 · rintro ⟨hw_h,hl_h⟩
   have hl_g:=hlen_iff.mp hl_h
   have heq:=hshort_eq hl_g
   exact ⟨(congrArg (fun u=>u.2.won) heq).symm.trans hw_h,hl_g⟩
 · rintro ⟨hw_g,hl_g⟩
   have heq:=hshort_eq hl_g
   exact ⟨(congrArg (fun u=>u.2.won) heq).trans hw_g,hlen_iff.mpr hl_g⟩
private theorem interactJob_done (sk : Secret) (out : Option (Message × Signature)) :
  interactJob sk (.done out) = .done (out,[]):=rfl
private theorem interactJob_askHash (sk : Secret) (q : Query) (cont : Answer→ SignAdv) :
  interactJob sk (.askHash q cont) = .ask q fun ans=>interactJob sk (cont ans):=rfl
private theorem interactJob_askSign (sk : Secret) (m : Message) (cont : Option Signature→ SignAdv) :
  interactJob sk (.askSign m cont) =
   link (Frozen.signFull wirePack sk m) fun out =>
    link (interactJob sk (cont out)) fun res => .done (res.1,(m,out) :: res.2):=rfl
private theorem play_interact_askSign (sk : Secret) (h : World) (m : Message)
  (cont : Option Signature→ SignAdv) :
  let s:=play h (Frozen.signFull wirePack sk m)
  let t:=play h (interactJob sk (cont s.2))
  play h (interactJob sk (.askSign m cont))=(s.1 ++ t.1,(t.2.1,(m,s.2) :: t.2.2)):=by
 intro s t
 rw [interactJob_askSign,play_link]
 dsimp only
 change (s.1 ++ (play h (link (interactJob sk (cont s.2)) fun res => .done (res.1,(m,s.2) :: res.2))).1,
  (play h (link (interactJob sk (cont s.2)) fun res => .done (res.1,(m,s.2) :: res.2))).2)=_
 rw [play_link]
 dsimp only
 change (s.1 ++ (t.1 ++ (play h (.done (t.2.1,(m,s.2) :: t.2.2))).1),
  (play h (.done (t.2.1,(m,s.2) :: t.2.2))).2)=_
 rw [play_done_eq,List.append_nil]
private theorem pair_eq_parts {α β : Type} {e : α × β} {a : α} {b : β} (h : e=(a,b)) :
    e.1=a∧e.2=b:=by
  subst h; exact ⟨rfl,rfl⟩
private theorem interactJob_signLog_sound (sk : Secret) (h : World) (a : SignAdv) :
   ∀ e ∈ (play h (interactJob sk a)).2.2,
     (play h (Frozen.signFull wirePack sk e.1)).2=e.2 ∧
     ∀ q ∈ (play h (Frozen.signFull wirePack sk e.1)).1.map Prod.fst,
       q ∈ (play h (interactJob sk a)).1.map Prod.fst:=by
 induction a with
 | done out =>
   intro e he
   rw [interactJob_done,done_result] at he
   cases he
 | askHash q cont ih =>
   intro e he
   rw [interactJob_askHash,play_ask_eq] at he ⊢
   obtain ⟨hout,hsub⟩:=ih (h q) e he
   exact ⟨hout,fun x hx=>List.mem_cons_of_mem _ (hsub x hx)⟩
 | askSign m cont ih =>
   intro e he
   have hp:=play_interact_askSign sk h m cont
   dsimp only at hp
   rw [hp] at he ⊢
   rcases List.mem_cons.mp he with heq | hrest
   · obtain ⟨h1,h2⟩:=pair_eq_parts heq
     refine ⟨by rw [h1,h2],fun x hx => ?_⟩
     rw [h1] at hx
     rw [List.map_append,List.mem_append]
     exact Or.inl hx
   · obtain ⟨hout,hsub⟩:=ih _ e hrest
     refine ⟨hout,fun x hx => ?_⟩
     rw [List.map_append,List.mem_append]
     exact Or.inr (hsub x hx)
theorem loggedGame_signLog_sound (sk : Secret) (h : World) (A : Key→ SignAdv) :
  let run:=play h (loggedGameJob sk A)
  ∀ e ∈ run.2.signLog,
   (play h (Frozen.signFull wirePack sk e.1)).2=e.2 ∧
   ∀ q ∈ (play h (Frozen.signFull wirePack sk e.1)).1.map Prod.fst,
    q ∈ run.1.map Prod.fst:=by
 intro run e he
 let pk:=(play h (Frozen.generate sk)).2
 rw [loggedGame_signLog] at he
 obtain ⟨hout,hsub⟩:=interactJob_signLog_sound sk h (A pk) e he
 refine ⟨hout,fun q hq => ?_⟩
 have hmem_inter:=hsub q hq
 cases hsubm : (play h (interactJob sk (A pk))).2.1 with
 | none =>
  have hlog:=congrArg Prod.fst (loggedGame_none_no_verify sk h A hsubm)
  change run.1=_ at hlog
  rw [hlog,List.map_append,List.mem_append]
  exact Or.inr hmem_inter
 | some pair =>
  rcases pair with ⟨m,sig⟩
  have hlog:=congrArg Prod.fst (loggedGame_some_verify sk h A m sig hsubm)
  change run.1=_ at hlog
  rw [hlog,List.map_append,List.map_append,List.mem_append,List.mem_append]
  exact Or.inl (Or.inr hmem_inter)
theorem loggedGame_accepted_forgery_witness (sk : Secret) (h : World) (A : Key→ SignAdv)
   (hwon : (play h (loggedGameJob sk A)).2.won=true) :
   let run:=play h (loggedGameJob sk A)
   let pk:=(play h (Frozen.generate sk)).2
   run.2.pk=pk ∧
   WithinLifetime run.2.signLog ∧
   ∃ (m_star : Message) (sig_star : Signature),
     run.2.submitted=some (m_star,sig_star) ∧
     run.2.verified=true ∧
     ¬ LogContains run.2.signLog m_star sig_star ∧
     (play h (verify concreteVerifier pk m_star sig_star)).2=true ∧
     ((play h (verify concreteVerifier pk m_star sig_star)).1.length=2249 ∧
      blocks (play h (verify concreteVerifier pk m_star sig_star)).1=2253) ∧
     (∀ q ∈ (play h (verify concreteVerifier pk m_star sig_star)).1.map Prod.fst,
       q ∈ run.1.map Prod.fst) ∧
     ∃ (v : Codec.CodecValue) (a b c d final : Pair),
       (Codec.emit sig_star).length=2747 ∧
       Codec.decode sig_star=some v ∧
       Codec.encode v=sig_star ∧
       Codec.decodeBytes (Codec.emit sig_star)=some v ∧
       Codec.encodeBytes v=Codec.emit sig_star ∧
       A156.Flow.validTop v (h (hashMsg (BitVec.ofFin v.salt) m_star)) ∧
       hashMsg (BitVec.ofFin v.salt) m_star ∈ run.1.map Prod.fst ∧
       A156.Flow.joined h m_star v a b c d ∧
       pkOf (h (rootKey final))=pk:=by
 intro run pk
 obtain ⟨hlife,m_star,sig_star,hsubm,hver,hfresh⟩:=(loggedGame_won_iff sk h A).mp hwon
 have hpk : run.2.pk=pk:=loggedGame_pk sk h A
 have hinter_some : (play h (interactJob sk (A pk))).2.1=some (m_star,sig_star):=by
   rw [← loggedGame_submitted sk h A]; exact hsubm
 have hfull:=loggedGame_some_verify sk h A m_star sig_star hinter_some
 dsimp only at hfull
 have hver_true : run.2.verified=true:=by
   have h2:=congrArg (fun u=>u.2.verified) hfull
   exact h2.trans hver
 have hcost:=A156.Frozen.accepted_cost h pk m_star sig_star hver
 have hver_sub : ∀ q ∈ (play h (verify concreteVerifier pk m_star sig_star)).1.map Prod.fst,
     q ∈ run.1.map Prod.fst:=by
   intro q hq
   have hlog:=congrArg Prod.fst hfull
   change run.1=_ at hlog
   rw [hlog,List.map_append,List.mem_append]
   exact Or.inr hq
 have hinsp : (play h (inspectBytes concreteVerifier pk m_star (Codec.emit sig_star))).2=true:=by
   rw [A156.Frozen.Wire.inspect_eq m_star concreteVerifier pk sig_star]
   exact hver
 obtain ⟨hlen2748,v,a,b,c,d,final,hdecB,hencB,hjoined,hroot,_⟩ :=
   A156.Frozen.Wire.accepted_bytes h pk m_star (Codec.emit sig_star) hinsp
 obtain ⟨v',hdec',hvt',hvplay'⟩:=A156.Flow.accepted concreteVerifier h pk m_star sig_star hver
 have hdec_eq : Codec.decode sig_star=some v:=by
   have hcb : Codec.decodeBytes (Codec.emit sig_star)=Codec.decode sig_star:=by
     unfold Codec.decodeBytes
     rw [if_pos hlen2748,Codec.load_emit]
   exact hcb.symm.trans hdecB
 have hv_eq : v' = v := Option.some.inj (hdec'.symm.trans hdec_eq)
 subst hv_eq
 have henc_sig : Codec.encode v' = sig_star := Codec.encode_decode hdec_eq
 have hq_in_ver : hashMsg (BitVec.ofFin v'.salt) m_star ∈
     (play h (verify concreteVerifier pk m_star sig_star)).1.map Prod.fst:=by
   rw [congrArg Prod.fst hvplay']
   exact List.mem_cons_self
 refine ⟨hpk,hlife,m_star,sig_star,hsubm,hver_true,hfresh,hver,hcost,hver_sub,
   v',a,b,c,d,final,hlen2748,hdec_eq,henc_sig,hdecB,hencB,hvt',
   hver_sub _ hq_in_ver,hjoined,hroot⟩
theorem loggedGame_won_same_msg_distinct_codec (sk : Secret) (h : World) (A : Key→ SignAdv)
  (hwon : (play h (loggedGameJob sk A)).2.won=true)
  (m_star : Message) (sig_star sig' : Signature)
  (hsubm : (play h (loggedGameJob sk A)).2.submitted=some (m_star,sig_star))
  (hrec : (m_star,some sig') ∈ (play h (loggedGameJob sk A)).2.signLog)
  (v_star v' : Codec.CodecValue)
  (hdec_star : Codec.decode sig_star=some v_star)
  (hdec' : Codec.decode sig' = some v') :
  sig_star ≠ sig' ∧ v_star ≠ v' := by
 obtain ⟨_,m₀,sig₀,hsub0,_,hfresh⟩:=(loggedGame_won_iff sk h A).mp hwon
 obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj (hsubm.symm.trans hsub0))
 have hne_sig : sig_star ≠ sig' := by
  intro heq
  subst heq
  exact hfresh ⟨(m_star,some sig_star),hrec,rfl,rfl⟩
 have hne_v : v_star ≠ v' := by
  intro heq
  subst heq
  have h1 : Codec.encode v_star=sig_star:=Codec.encode_decode hdec_star
  have h2 : Codec.encode v_star = sig' := Codec.encode_decode hdec'
  exact hne_sig (h1.symm.trans h2)
 exact ⟨hne_sig,hne_v⟩
end A156.Early.LoggedForgery
end
end
section
noncomputable section
namespace A156.Guess
open A156.Trace A156.Window A156.Flow A156.Paid A156.Support A156.Frequency
open A156.Early.KeyHiding A156.Early.Weighted A156.Early.StoppedPrefix A156.Early.LoggedForgery
open scoped Classical
attribute [local irreducible] A156.Frozen.Wire.pack A156.Frozen.verifier
 A156.Frozen.generate A156.Frozen.signFull A156.Flow.verify A156.Trace.play
 loggedGameJob
abbrev PairWorld:=World × World
theorem swapa (seed k : Key) (g r : World) :
  let p' := swapPrfRow k (g,r)
  (fun m=>(play (patchPrfRow 0#128 p'.1 p'.2)
   (Frozen.signFull Frozen.Wire.pack (mkSecret seed 0#128) m)).2) =
  (fun m=>(play g (Frozen.signFull Frozen.Wire.pack (mkSecret seed k) m)).2) :=
 funext fun m=>signFull_blind_eq Frozen.Wire.pack seed k m g r
theorem swapb (seed k : Key) (g r : World) :
  let p' := swapPrfRow k (g,r)
  (play p'.1 (Frozen.generate (mkSecret seed 0#128))).2 =
  (play g (Frozen.generate (mkSecret seed k))).2 :=
 generate_blind_eq Frozen.Wire.pack seed k g r
theorem flip {α : Type} (k : Key) (f h : PairWorld→ α)
    (eq : ∀ g r,f (swapPrfRow k (g,r))=h (g,r)) (x : PairWorld) :
    h (swapPrfRow k x)=f x:=by
  have e : ∀ p,f (swapPrfRow k p)=h p:=fun ⟨g,r⟩=>eq g r
  exact (e _).symm.trans (congrArg f (swapPrfRow_involution k x))
theorem row_answers (seed k : Key) (x : PairWorld) :
  (fun m=>(play (swapPrfRow k x).1 (Frozen.signFull Frozen.Wire.pack (mkSecret seed k) m)).2) =
  (fun m=>(play (patchPrfRow 0#128 x.1 x.2) (Frozen.signFull Frozen.Wire.pack (mkSecret seed 0#128) m)).2) :=
 flip k (fun p m=>(play (patchPrfRow 0#128 p.1 p.2)
  (Frozen.signFull Frozen.Wire.pack (mkSecret seed 0#128) m)).2)
  (fun p m=>(play p.1 (Frozen.signFull Frozen.Wire.pack (mkSecret seed k) m)).2)
  (swapa seed k) x
theorem row_key (seed k : Key) (x : PairWorld) :
  (play (swapPrfRow k x).1 (Frozen.generate (mkSecret seed k))).2 =
  (play x.1 (Frozen.generate (mkSecret seed 0#128))).2 :=
 flip k (fun p=>(play p.1 (Frozen.generate (mkSecret seed 0#128))).2)
  (fun p=>(play p.1 (Frozen.generate (mkSecret seed k))).2)
  (swapb seed k) x
def asks (g : World) (sig : Message→ Option Signature) : SignAdv→ Nat→ Nat→ Log
 | .done _,_,_=>[]
 | .askHash _ _,0,_=>[]
 | .askHash q cont,rem+1,lim =>
   let tail:=asks g sig (cont (g q)) rem lim
   if (classifyPrf q).isSome then (q,g q) :: tail else tail
 | .askSign _ _,0,_=>[]
 | .askSign _ _,_+1,0=>[]
 | .askSign m cont,rem+1,lim+1=>asks g sig (cont (sig m)) rem lim
def trace (seed : Key) (A : Key→ SignAdv) (x : PairWorld) (Q L : Nat) :=
 asks x.1 (fun m=>(play (patchPrfRow 0#128 x.1 x.2)
  (Frozen.signFull Frozen.Wire.pack (mkSecret seed 0#128) m)).2)
  (A (play x.1 (Frozen.generate (mkSecret seed 0#128))).2) Q L
theorem row_hit_iff (k : Key) (x : PairWorld) (s : Message→ Option Signature)
   (a : SignAdv) (q l : Nat) :
   HitPrfKey k (asks (swapPrfRow k x).1 s a q l) ↔
   HitPrfKey k (asks x.1 s a q l):=by
 induction a generalizing q l with
 | done=>simp only [asks]
 | askHash z cont ih =>
   cases q with
   | zero=>simp only [asks]
   | succ q =>
     by_cases key : ∃ m,z=secretMsg k m
     · obtain ⟨m,hm⟩:=key
       have hz:=(classifyPrf_iff z k m).mpr hm
       constructor <;> intro _ <;> refine ⟨m,?_⟩ <;>
         simp only [asks,hz,Option.isSome_some,ite_true,List.map_cons,List.mem_cons] <;> exact Or.inl hm.symm
     · have same : (swapPrfRow k x).1 z=x.1 z :=
         swapPrfRow_fst_ne_key k x.1 x.2 (not_exists.mp key)
       simp only [asks,same]
       split
       · have cons (xs : Log) : HitPrfKey k ((z,x.1 z)::xs) ↔ HitPrfKey k xs:=by
           simp only [HitPrfKey,List.map_cons,List.mem_cons]
           exact exists_congr fun m=>or_iff_right (Ne.symm (not_exists.mp key m))
         rw [cons,cons]
         exact ih (x.1 z) q l
       · exact ih (x.1 z) q l
 | askSign m cont ih =>
   cases q with
   | zero=>simp only [asks]
   | succ q =>
     cases l with
     | zero=>simp only [asks]
     | succ l=>exact ih (s m) q l
def realHit (seed : Key) (A : Key→ SignAdv) (Q L : Nat) (g : World) (k : Key) :=
 HitPrfKey k (asks g (fun m=>(play g (Frozen.signFull Frozen.Wire.pack (mkSecret seed k) m)).2)
  (A (play g (Frozen.generate (mkSecret seed k))).2) Q L)
theorem first_touch (seed : Key) (A : Key→ SignAdv) (Q L : Nat) (x : PairWorld) (k : Key) :
  realHit seed A Q L (swapPrfRow k x).1 k ↔ HitPrfKey k (trace seed A x Q L):=by
 unfold realHit trace
 rw [row_answers,row_key]
 exact row_hit_iff k x _ _ _ _
end A156.Guess
end
end
section
noncomputable section
namespace A156.Guess
open A156.Trace A156.Window A156.Flow A156.Paid A156.Support A156.Frequency
open A156.Early.KeyHiding A156.Early.Weighted A156.Early.StoppedPrefix A156.Early.LoggedForgery
open scoped Classical
attribute [local irreducible] A156.Frozen.Wire.pack A156.Frozen.verifier
 A156.Frozen.generate A156.Frozen.signFull A156.Flow.verify A156.Trace.play
 loggedGameJob
def publicWorlds (seed : Key) (z : World) (A : Key→ SignAdv) (Q : Nat) :=
 prodList (loggedWorlds seed z A Q) (prfRowWorlds z)
theorem positive (seed : Key) (z : World) (A : Key→ SignAdv) (Q : Nat) :
  0 < (publicWorlds seed z A Q).length:=by
 unfold publicWorlds
 rw [prodList_length]
 exact Nat.mul_pos (loggedWorlds_nonempty seed z A Q) (prfRowWorlds_nonempty z)
theorem transport (seed : Key) (z : World) (A : Key→ SignAdv) (Q : Nat)
  (P : World × Key→ Prop) :
  (prfRowWorlds z).length * mass (prodList (loggedWorlds seed z A Q) (words 128)) P =
   wsum (publicWorlds seed z A Q) fun x=>mass (words 128) fun k=>P ((swapPrfRow k x).1,k):=by
 let X:=loggedWorlds seed z A Q
 let K:=words 128
 let R:=prfRowWorlds z
 let XX:=publicWorlds seed z A Q
 let p:=fun t : PairWorld × Key=>P ((swapPrfRow t.2 t.1).1,t.2)
 have co : wsum XX (fun x=>mass K (fun k=>P ((swapPrfRow k x).1,k))) =
   mass (prodList XX K) p:=(mass_prodList_left XX K p).symm
 rw [co,mass_prodList_swap XX K,mass_prodList_swap X K,← wsum_mul_left]
 apply wsum_congr
 intro k _
 have e : (XX.map (swapPrfRow k)).Perm XX :=
  swapPrfRow_perm (secretMsg_in_stoppedDomain seed (embedGameAdv A) Q) k
 have h:=mass_perm e (fun x=>P (x.1,k))
 rw [← wsum_ind_eq_mass,wsum_map] at h
 exact ((mass_prodList_fst X R (fun g=>P (g,k))).symm.trans h.symm).trans
  (wsum_ind_eq_mass XX (fun x=>p (x,k)))
def distinct (log : Log):=mass (words 128) fun k=>HitPrfKey k log
end A156.Guess
end
end
section
noncomputable section
namespace A156.Guess
open A156.Trace A156.Window A156.Flow A156.Paid A156.Support A156.Frequency
open A156.Early.KeyHiding A156.Early.Weighted A156.Early.StoppedPrefix A156.Early.LoggedForgery
open scoped Classical
attribute [local irreducible] A156.Frozen.Wire.pack A156.Frozen.verifier
 A156.Frozen.generate A156.Frozen.signFull A156.Flow.verify A156.Trace.play
 loggedGameJob
def worksAt (seed : Key) (x : PairWorld) :=
 ∀ m,∃ v,
  (play (patchPrfRow 0#128 x.1 x.2) (Frozen.signFull Frozen.Wire.pack (mkSecret seed 0#128) m)).2=some v ∧
  (play x.1 (verify Frozen.verifier (play x.1 (Frozen.generate (mkSecret seed 0#128))).2 m v)).2=true
theorem works_row (seed k : Key) (x : PairWorld) :
   Shared.works Frozen.Wire.pack (mkSecret seed k) Frozen.verifier (swapPrfRow k x).1 ↔
     worksAt seed x:=by
 unfold Shared.works worksAt
 rw [row_key]
 refine forall_congr' fun m => exists_congr fun v => ?_
 have he:=congrFun (row_answers seed k x) m
 have hv:=verify_blind_eq Frozen.verifier frozen_verifier_noPrf
   (play x.1 (Frozen.generate (mkSecret seed 0#128))).2 m v k x.1 x.2
 exact and_congr (iff_of_eq (congrArg (· = some v) he))
   (iff_of_eq (congrArg (· = true) hv))
def success (seed : Key) (A : Key→ SignAdv) (Q : Nat) (v : World × Key) :=
 LoggedWinInBudget seed A Q v ∧
 Shared.works Frozen.Wire.pack (mkSecret seed v.2) Frozen.verifier v.1
def winsOn (seed : Key) (A : Key→ SignAdv) (Q : Nat) (x : PairWorld) (k : Key) :=
 success seed A Q ((swapPrfRow k x).1,k)
def remains (seed : Key) (A : Key→ SignAdv) (Q L : Nat) (x : PairWorld) :=
 ∃ k,winsOn seed A Q x k ∧ ¬realHit seed A Q L (swapPrfRow k x).1 k
def due (seed : Key) (A : Key→ SignAdv) (Q L : Nat) (x : PairWorld) : Nat :=
 if worksAt seed x then
  if remains seed A Q L x then 2^128 else distinct (trace seed A x Q L)
 else 0
theorem fiber_bound (seed : Key) (A : Key→ SignAdv) (Q L : Nat) (x : PairWorld) :
   mass (words 128) (winsOn seed A Q x) ≤ due seed A Q L x:=by
 unfold due
 split
 · split
   · rw [← words_length 128]
     exact List.countP_le_length
   · next no =>
     apply A156.Early.Falling.mass_mono
     intro k _ hk
     exact (first_touch seed A Q L x k).mp (by
       exact Classical.byContradiction fun missed=>no ⟨k,hk,missed⟩)
 · next off =>
   rw [← wsum_ind_eq_mass]
   refine Nat.le_of_eq ((wsum_congr _ (v:=fun _=>0) ?_).trans (wsum_zero _))
   intro k _
   exact if_neg fun win=>off ((works_row seed k x).mp win.2)
theorem split_good (seed : Key) (z : World) (A : Key→ SignAdv) (Q L : Nat) :
  (prfRowWorlds z).length * mass (prodList (loggedWorlds seed z A Q) (words 128))
   (success seed A Q) ≤ wsum (publicWorlds seed z A Q) (due seed A Q L):=by
 rw [transport]
 exact wsum_le _ fun x _=>fiber_bound seed A Q L x
end A156.Guess
end
end
section
noncomputable section
namespace A156.Signed
open A156.Trace A156.Window A156.Sampling A156.Paid
open A156.Flow A156.Detach A156.Frozen A156.Shared
open A156.Early.FrozenO1 A156.Early.StoppedPrefix A156.Early.PaxInterface
open A156.Early.LoggedForgery
open scoped Classical
attribute [local irreducible] generate signFull Wire.pack verifier retained play Codec.encode Codec.decode Codec.emit Codec.encodeBytes Wire.value Wire.raw loggedGameJob attempt
abbrev Name:=Salt × Message
abbrev Adversary:=Key→ SignAdv
def address (n : Name):=hashMsg n.1 n.2
def draw (h : World) (n : Name):=readDraw (h (address n))
def game (h : World) (sk : Secret) (A : Adversary):=play h (loggedGameJob sk A)
variable {h : World} {sk : Secret} {A : Adversary} {m : Message} {sig : Signature}
    {n : Name}
end A156.Signed
end
end
section
noncomputable section
namespace A156.Supply
open A156.Flow A156.Window A156.Trace A156.Frequency A156.Sampling A156.Support
open A156.OfferFresh A156.OfferCheck A156.Frozen A156.Leaves A156.Pools A156.Retire A156.Numbers
open A156.Physical A156.Run
open scoped Classical
attribute [local irreducible] Offer.M Flow.limit
theorem privQueries_subset_cells (pack : Packer) (sk : Secret) (u : Verifier)
  (p : Position) (l : Layer) : privQueries p l ⊆ Shared.cells pack sk u :=
 fun _ h=>List.mem_append.mpr (.inl (privQueries_subset_domain _ _ _ p l h))
theorem closedOn_shared_worlds (pack : Packer) (sk : Secret) (u : Verifier)
  (z : World) (p : Position) (l : Layer) :
  ClosedOn (Shared.worlds pack sk u z) (privQueries p l) :=
 closedOn_allTables z (privQueries_subset_cells pack sk u p l)
theorem bounds_of_resampling {a : Atlas} {xs : List World} {r : Renderer} {sk : Secret}
    (cs : Layer→ Cuts)
    (cl : ∀ p l,ClosedOn xs (privQueries p l))
    (bound : ∀ l p,∀ D : List Leaf,D.Nodup→ D ⊆ pool a l→ lookup p l ∉ D→ D.length < depth l→
      ∀ g₀ ∈ xs,Offer.others (sheet r sk) D g₀ → ∀ c ∈ cs l,
        2 ^ c.2 * mass (allTables g₀ (privQueries p l)) (fun g=>actual sk p l g < c.1) ≤
          (allTables g₀ (privQueries p l)).length) :
    OfferFresh.Bounds a xs r sk cs :=
  fun l p D nd sub apart size =>
    dyadic_law_of_closedOn (cl p l) (others_invariant_outside r sk sub apart)
      (actual sk p l) (cs l) (bound l p D nd sub apart size)
def OwnerMomentBound (z₀ : World) (p : Position) : Prop :=
 ∀ tops : List Pair,
  let xs:=allTables z₀ (privQueries p 0)
  2 ^ bits 0 * weighted xs (fun g=>cursorSupply (ownerInitCursor p tops) g (limit 0))
   (fun _=>True) (exactWeight 0) (List.range (limit 0 + 1)) ≤ Offer.M ^ limit 0 * xs.length
def OwnerDyadicBound (z₀ : World) (p : Position) (cuts : Cuts) : Prop :=
 ∀ tops : List Pair,∀ c ∈ cuts,
  let xs:=allTables z₀ (privQueries p 0)
  2 ^ c.2 * mass xs (fun g=>cursorSupply (ownerInitCursor p tops) g (limit 0) < c.1) ≤
   xs.length
def TreeDyadicBound (z₀ : World) (p : Position) (l : Layer) (cuts : Cuts) : Prop :=
 l ≠ 0→ ∀ rs : List Node,∀ c ∈ cuts,
  let xs:=allTables z₀ (privQueries p l)
  2 ^ c.2 * mass xs (fun g=>cursorSupply (treeInitCursor l p rs) g (limit l) < c.1) ≤
   xs.length
theorem bounds_of_standalone {a : Atlas} {xs : List World} {r : Renderer} {sk : Secret}
    {z₀ : World} {cs : Layer→ Cuts}
    (cl : ∀ p l,ClosedOn xs (privQueries p l))
    (own : ∀ p,OwnerDyadicBound z₀ p (cs 0))
    (tree : ∀ p l,TreeDyadicBound z₀ p l (cs l)) :
    OfferFresh.Bounds a xs r sk cs:=by
  apply bounds_of_resampling cs cl
  intro l p D _ sub apart _ g₀ _ _ c hc
  by_cases h0 : l=0
  · subst h0
    let tops:=ownerPairs (eval g₀ (forest (seedOf sk) p))
    have hmem : ∀ g ∈ allTables g₀ (privQueries p 0),
        (actual sk p 0 g < c.1) ↔ (cursorSupply (ownerInitCursor p tops) g (limit 0) < c.1):=by
      intro g hg
      have hout : AgreeOutside (privQueries p 0) g₀ g:=(complete g₀ (privQueries p 0) g).mp hg
      rw [actual_eq_cursorSupply_fixed sk p 0 hout,canonical_layer0]
    rw [mass_congr_mem _ hmem,
      mass_rebind_eq (P:=fun g=>cursorSupply (ownerInitCursor p tops) g (limit 0) < c.1)
        (fun g h eq=>by
          have hs : cursorSupply (ownerInitCursor p tops) h (limit 0) =
              cursorSupply (ownerInitCursor p tops) g (limit 0) :=
            owner_cursorSupply_depends_only_on_private p tops (limit 0) g h eq
          rw [hs]) g₀ z₀,
      allTables_length_eq (privQueries p 0) g₀ z₀]
    exact own p tops c hc
  · let rs := eval g₀ (canon (seedOf sk) (Frozen.lower l) (treeAt p (Frozen.lower l)))
    have hmem : ∀ g ∈ allTables g₀ (privQueries p l),
        (actual sk p l g < c.1) ↔ (cursorSupply (treeInitCursor l p rs) g (limit l) < c.1):=by
      intro g hg
      have hout : AgreeOutside (privQueries p l) g₀ g:=(complete g₀ (privQueries p l) g).mp hg
      rw [actual_eq_cursorSupply_fixed sk p l hout,canonical_layer_pos _ _ _ h0]
    rw [mass_congr_mem _ hmem,
      mass_rebind_eq (P:=fun g=>cursorSupply (treeInitCursor l p rs) g (limit l) < c.1)
        (fun g h eq=>by
          have hs : cursorSupply (treeInitCursor l p rs) h (limit l) =
              cursorSupply (treeInitCursor l p rs) g (limit l) :=
            tree_cursorSupply_depends_only_on_private h0 p rs (limit l) g h eq
          rw [hs]) g₀ z₀,
      allTables_length_eq (privQueries p l) g₀ z₀]
    exact tree p l h0 rs c hc
theorem sameLayer_of_schedules {a : Atlas} {xs : List World} {r : Renderer} {sk : Secret}
    {z₀ : World} (choice : Layer→ Fin 3)
    (bal : BalancedKeys xs)
    (cl : ∀ p l,ClosedOn xs (privQueries p l))
    (own : ∀ p,OwnerDyadicBound z₀ p (schedules (choice 0) 0))
    (tree : ∀ p l,TreeDyadicBound z₀ p l (schedules (choice l) l)) :
    Pools.sameLayer a xs (Physical.view (Frozen.signer r) sk) :=
  OfferFresh.from_schedules choice bal (bounds_of_standalone cl own tree)
theorem shortage_bound_of_goodEvent {p : Position} {l : Layer} {c₀ : Cursor}
    {P : List Query} (sub : P ⊆ privQueries p l)
    {N k : Nat} {z₀ : World} {Good : World→ Prop}
    (dep : DependsOnlyOn P (fun g=>cursorSupply c₀ g N))
    (no_short : ∀ g ∈ allTables z₀ P,Good g→ ∀ i < N,(cursorPair c₀ g i).isSome=true)
    (rare_bad : 2 ^ k * mass (allTables z₀ P) (fun g => ¬ Good g) ≤ (allTables z₀ P).length) :
    2 ^ k * mass (allTables z₀ (privQueries p l)) (fun g=>cursorSupply c₀ g N < N) ≤
      (allTables z₀ (privQueries p l)).length:=by
  have hsub : 2 ^ k * mass (allTables z₀ P) (fun g=>cursorSupply c₀ g N < N) ≤
      1 * (allTables z₀ P).length:=by
    rw [Nat.one_mul]
    apply Nat.le_trans (Nat.mul_le_mul_left (2 ^ k) _) rare_bad
    apply List.countP_mono_left
    intro g hg
    simp only [decide_eq_true_eq]
    intro hlt hgood
    obtain ⟨i,hi,hnone⟩:=(cursorSupply_lt_iff c₀ g N).mp hlt
    have hsome:=no_short g hg hgood i hi
    rw [hnone] at hsome
    contradiction
  simpa only [Nat.one_mul] using
    tail_of_subsupport sub dep N (2 ^ k) 1 z₀ z₀ hsub
theorem sameLayer_of_fullCap {a : Atlas} {xs : List World} {r : Renderer} {sk : Secret}
    {z₀ : World}
    (bal : BalancedKeys xs)
    (cl : ∀ p l,ClosedOn xs (privQueries p l))
    (h0 : ∀ p tops,2 ^ 29 * mass (allTables z₀ (privQueries p 0))
      (fun g=>cursorSupply (ownerInitCursor p tops) g (limit 0) < limit 0) ≤
      (allTables z₀ (privQueries p 0)).length)
    (h1 : ∀ p rs,2 ^ 25 * mass (allTables z₀ (privQueries p 1))
      (fun g=>cursorSupply (treeInitCursor 1 p rs) g (limit 1) < limit 1) ≤
      (allTables z₀ (privQueries p 1)).length)
    (h2 : ∀ p rs,2 ^ 38 * mass (allTables z₀ (privQueries p 2))
      (fun g=>cursorSupply (treeInitCursor 2 p rs) g (limit 2) < limit 2) ≤
      (allTables z₀ (privQueries p 2)).length)
    (h3 : ∀ p rs,2 ^ 44 * mass (allTables z₀ (privQueries p 3))
      (fun g=>cursorSupply (treeInitCursor 3 p rs) g (limit 3) < limit 3) ≤
      (allTables z₀ (privQueries p 3)).length) :
    Pools.sameLayer a xs (Physical.view (Frozen.signer r) sk):=by
  apply sameLayer_of_schedules (z₀ := z₀) (fun _=>1) bal cl
  · intro p tops c hc
    simp only [schedules,List.mem_singleton] at hc
    subst hc
    have hl0 : limit 0=704100:=by unfold Flow.limit; rfl
    simpa only [hl0] using h0 p tops
  · intro p l nz rs c hc
    have hl : l=1∨l=2∨l=3:=by
      match l with
      | ⟨0,_⟩=>exact False.elim (nz rfl)
      | ⟨1,_⟩=>exact .inl rfl
      | ⟨2,_⟩=>exact .inr (.inl rfl)
      | ⟨3,_⟩=>exact .inr (.inr rfl)
    rcases hl with rfl | rfl | rfl
    · simp only [schedules,List.mem_singleton] at hc
      subst hc
      have hl1 : limit 1=1008600:=by unfold Flow.limit; rfl
      simpa only [hl1] using h1 p rs
    · simp only [schedules,List.mem_singleton] at hc
      subst hc
      have hl2 : limit 2=1037500:=by unfold Flow.limit; rfl
      simpa only [hl2] using h2 p rs
    · simp only [schedules,List.mem_singleton] at hc
      subst hc
      have hl3 : limit 3=1533400:=by unfold Flow.limit; rfl
      simpa only [hl3] using h3 p rs
theorem shared_sameLayer_of_fullCap (pack : Packer) (sk : Secret) (u : Verifier)
  (z z₀ : World) (a : Atlas)
  (h0 : ∀ p tops,2 ^ 29 * mass (allTables z₀ (privQueries p 0))
   (fun g=>cursorSupply (ownerInitCursor p tops) g (limit 0) < limit 0) ≤
   (allTables z₀ (privQueries p 0)).length)
  (h1 : ∀ p rs,2 ^ 25 * mass (allTables z₀ (privQueries p 1))
   (fun g=>cursorSupply (treeInitCursor 1 p rs) g (limit 1) < limit 1) ≤
   (allTables z₀ (privQueries p 1)).length)
  (h2 : ∀ p rs,2 ^ 38 * mass (allTables z₀ (privQueries p 2))
   (fun g=>cursorSupply (treeInitCursor 2 p rs) g (limit 2) < limit 2) ≤
   (allTables z₀ (privQueries p 2)).length)
  (h3 : ∀ p rs,2 ^ 44 * mass (allTables z₀ (privQueries p 3))
   (fun g=>cursorSupply (treeInitCursor 3 p rs) g (limit 3) < limit 3) ≤
   (allTables z₀ (privQueries p 3)).length) :
  Pools.sameLayer a (Shared.worlds pack sk u z) (Physical.view (Shared.control pack) sk) :=
 sameLayer_of_fullCap (Shared.balances pack sk u z) (closedOn_shared_worlds pack sk u z)
  h0 h1 h2 h3
theorem shared_pieces_of_sameLayer (pack : Packer) (sk : Secret) (u : Verifier)
   (z : World) (a : Atlas)
   (law : Pools.sameLayer a (Shared.worlds pack sk u z) (Physical.view (Shared.control pack) sk))
   (cb : ∀ g ∈ Shared.worlds pack sk u z,¬ Shared.topError pack sk g→ Shared.honest pack sk u g) :
   let xs:=Shared.worlds pack sk u z
   let ext:=mass xs (Shared.heavy pack sk a)
   let fuelN:=mass xs (exhausted a (Shared.tag pack sk) project (Shared.ok a))
   let capN:=mass xs (rejected a (Shared.tag pack sk) project (Shared.ok a))
   mass xs (fun g => ¬ Shared.works pack sk u g) ≤
     mass xs (Shared.topError pack sk) + ext + (fuelN + capN) ∧
   2 ^ 148 * ext ≤ xs.length∧2 ^ 510 * fuelN ≤ xs.length∧2 ^ 146 * capN ≤ xs.length:=by
 let xs:=Shared.worlds pack sk u z
 let miss:=fun g=>Shared.ok a (Shared.tag pack sk g)∧Missing (Shared.control pack) sk g
 have peel : mass xs (fun g => ¬ Shared.works pack sk u g) ≤
     mass xs (Shared.topError pack sk) + mass xs (Shared.heavy pack sk a) + mass xs miss:=by
   apply Nat.le_trans _ (Nat.add_le_add_right
     (Counts.union (xs:=xs) (Shared.topError pack sk) (Shared.heavy pack sk a)) (mass xs miss))
   apply Nat.le_trans _ (Counts.union (fun g=>Shared.topError pack sk g∨Shared.heavy pack sk a g) miss)
   apply List.countP_mono_left
   intro g hg
   simp only [decide_eq_true_eq]
   exact Shared.alternatives pack sk u a g (cb g hg)
 obtain ⟨sep,uni,av⟩:=ready (Shared.control pack) sk xs a (Shared.separated pack sk)
   (fun _ _=>Shared.one_balanced pack sk u z _)
 have uni' : Uniform a xs project (Shared.ok a) := fun j h => uni j h.1
 have stream:=fresh a xs (Shared.tag pack sk) project (Shared.ok a) sep uni'
 have floor : ∀ j,Shared.ok a j→ 2296633098240 ≤ Weights.totalWeight (line a (project j)).good :=
   fun _ h=>Tolls.retain a _ h.2
 refine ⟨Nat.le_trans peel (Nat.add_le_add_left
     (classify (Shared.control pack) sk a xs (Shared.tag pack sk) project (Shared.ok a) av) _),
   TailRates.rare a xs (Physical.view (Shared.control pack) sk) law,?_,?_⟩
 · exact Nat.le_trans (Masks.mix (b:=510) (Shared.tag pack sk)
     (fun j=>line a (project j)) (Shared.ok a) stream floor conservative_fuel)
     List.countP_le_length
 · exact Within.together a xs (Shared.tag pack sk) project Detach.HasSheet sep uni law
end A156.Supply
end
end
section
noncomputable section
namespace A156.TopSep
open A156.Flow A156.Window A156.Trace A156.Frequency A156.Sampling
open A156.Support A156.Counts A156.Supply A156.P2 A156.P2.Hard A156.Paid
open scoped Classical
theorem mass_eq_of_swap {xs : List World} {q : Query} (bal : Balanced xs q)
    (a b : Answer) (P : World→ Prop) :
    mass xs (fun g=>P (swap q a b g))=mass xs P:=by
  have hp:=List.Perm.countP_eq (fun g=>decide (P g)) (bal a b)
  unfold mass at *
  rw [← hp,List.countP_map]
  rfl
theorem mass_point_eq_of_put {xs : List World} {q : Query} (bal : Balanced xs q)
    (v : World) (b : Answer) :
    mass xs (fun g=>g=v)=mass xs (fun g=>g=put v q b):=by
  rw [← mass_eq_of_swap bal (v q) b (fun g=>g=put v q b)]
  apply mass_congr
  intro g
  constructor
  · rintro rfl
    funext y
    by_cases hy : y=q
    · subst hy
      simp [swap,Frequency.flip,put]
    · simp [swap,put,hy]
  · intro h
    have h2:=congrArg (swap q (v q) b) h
    rw [swap_involution] at h2
    rw [h2]
    funext y
    by_cases hy : y=q
    · subst hy
      simp [swap,Frequency.flip,put]
    · simp [swap,put,hy]
theorem mass_point_eq_of_balanced {xs : List World} {S : List Query}
    (hbal : ∀ q ∈ S,Balanced xs q) {v₁ v₂ : World} (hout : AgreeOutside S v₁ v₂) :
    mass xs (fun g=>g=v₁)=mass xs (fun g=>g=v₂):=by
  induction S generalizing v₁ with
  | nil =>
    have heq : v₁ = v₂ := funext fun y=>(hout y (by simp)).symm
    subst heq
    rfl
  | cons q S ih =>
    have h1:=mass_point_eq_of_put (hbal q List.mem_cons_self) v₁ (v₂ q)
    rw [h1]
    apply ih (fun x hx=>hbal x (List.mem_cons_of_mem _ hx))
    intro y hy
    by_cases hq : y=q
    · subst hq
      simp [put]
    · simp only [put,if_neg hq]
      exact hout y (by simp [hq,hy])
theorem ratSum_filterP_point {xs : List World} (v : World) (w : World→ Rat) :
    ratSum (filterP xs (fun g=>g=v)) w=(mass xs (fun g=>g=v) : Rat) * w v:=by
  have hcongr : ratSum (filterP xs (fun g=>g=v)) w =
      ratSum (filterP xs (fun g=>g=v)) (fun _=>w v):=by
    apply ratSum_congr
    intro g hg
    rw [(mem_filterP.mp hg).2]
  rw [hcongr,ratSum_const,← mass_eq_filterP_length,Rat.mul_comm]
theorem filterP_and_eq {α : Type} (xs : List α) (P Q : α → Prop) :
    filterP (filterP xs P) Q=filterP xs (fun a=>P a∧Q a):=by
  induction xs with
  | nil=>rfl
  | cons a xs ih =>
    by_cases hP : P a
    · rw [filterP_cons_pos hP]
      by_cases hQ : Q a
      · rw [filterP_cons_pos hQ,filterP_cons_pos (P:=fun x=>P x∧Q x) ⟨hP,hQ⟩,ih]
      · rw [filterP_cons_neg hQ,filterP_cons_neg (P:=fun x=>P x∧Q x) (fun h=>hQ h.2),ih]
    · rw [filterP_cons_neg hP,filterP_cons_neg (P:=fun x=>P x∧Q x) (fun h=>hP h.1),ih]
theorem ratSum_fiber_eq_mul_allTables {xs : List World} {S : List Query}
    (hbal : ∀ q ∈ S,Balanced xs q) (z g₀ : World) (w : World→ Rat) :
    ratSum (filterP xs (fun g=>maskOut S z g=maskOut S z g₀)) w =
      (mass xs (fun g=>g=g₀) : Rat) * ratSum (allTables g₀ S) w:=by
  let ys:=filterP xs (fun g=>maskOut S z g=maskOut S z g₀)
  have hcov : ∀ g ∈ ys,g ∈ allTables g₀ S:=by
    intro g hg
    have hm : maskOut S z g=maskOut S z g₀ := (mem_filterP.mp hg).2
    exact (complete g₀ S g).mpr (agreeOutside_symm ((maskOut_eq_iff S z g g₀).mp hm))
  have hpart:=ratSum_partition ys (fun g=>g) w (allTables g₀ S) (allTables_nodup g₀ S) hcov
  rw [hpart,← ratSum_mul_left]
  apply ratSum_congr
  intro v hv
  rw [ratSum_filterP_point]
  have hout : AgreeOutside S g₀ v:=(complete g₀ S v).mp hv
  have hmask : maskOut S z v=maskOut S z g₀ :=
    (maskOut_eq_iff S z v g₀).mpr (agreeOutside_symm hout)
  have hmass_ys : mass ys (fun g=>g=v)=mass xs (fun g=>g=v):=by
    rw [mass_eq_filterP_length,filterP_and_eq,← mass_eq_filterP_length]
    apply mass_congr
    intro g
    exact ⟨And.right,fun e=>⟨e ▸ hmask,e⟩⟩
  rw [hmass_ys,mass_point_eq_of_balanced hbal (agreeOutside_symm hout)]
theorem length_fiber_eq_mul_allTables {xs : List World} {S : List Query}
    (hbal : ∀ q ∈ S,Balanced xs q) (z g₀ : World) :
    ((filterP xs (fun g=>maskOut S z g=maskOut S z g₀)).length : Rat) =
      (mass xs (fun g=>g=g₀) : Rat) * ((allTables g₀ S).length : Rat):=by
  have h:=ratSum_fiber_eq_mul_allTables hbal z g₀ (fun _=>(1 : Rat))
  simpa only [ratSum_const,Rat.one_mul] using h
theorem ratSum_le_of_balanced {xs : List World} {S : List Query}
    (hbal : ∀ q ∈ S,Balanced xs q) (w : World→ Rat) (B : Rat)
    (bound : ∀ g₀ ∈ xs,ratSum (allTables g₀ S) w ≤ B * ((allTables g₀ S).length : Rat)) :
    ratSum xs w ≤ B * (xs.length : Rat):=by
  let z : World:=fun _=>0
  have h1:=ratSum_partition_obs xs (maskOut S z) w
  have h2:=ratSum_partition_obs xs (maskOut S z) (fun _=>B)
  have hconst : ratSum xs (fun _=>B)=B * (xs.length : Rat):=ratSum_const xs B
  rw [h1,← hconst,h2]
  apply ratSum_mono
  intro u hu
  have hmem : u ∈ xs.map (maskOut S z):=(mem_dedupList _ u).mp hu
  obtain ⟨g₀,hg₀,rfl⟩:=List.mem_map.mp hmem
  rw [ratSum_fiber_eq_mul_allTables hbal z g₀ w,ratSum_const,
    length_fiber_eq_mul_allTables hbal z g₀]
  have hnn : (0 : Rat) ≤ (mass xs (fun g=>g=g₀) : Rat):=Rat.natCast_nonneg
  have hm:=Rat.mul_le_mul_of_nonneg_left (bound g₀ hg₀) hnn
  have heq : (mass xs (fun g=>g=g₀) : Rat) * (B * ((allTables g₀ S).length : Rat)) =
      B * ((mass xs (fun g=>g=g₀) : Rat) * ((allTables g₀ S).length : Rat)):=by
    rw [← Rat.mul_assoc,← Rat.mul_assoc,Rat.mul_comm _ B]
  rwa [heq] at hm
theorem mgfLe_of_balanced {A : Type} {z : Rat} {p : Job A} {xs : List World}
    {S : List Query} {B : Rat} (hbal : ∀ q ∈ S,Balanced xs q)
    (bound : ∀ g₀ ∈ xs,mgfLe z p (allTables g₀ S) B) :
    mgfLe z p xs B :=
  ratSum_le_of_balanced hbal (fun g=>z ^ blocks (play g p).1) B bound
theorem ratSum_ind_eq_mass {α : Type} (xs : List α) (P : α → Prop) :
    ratSum xs (fun a=>if P a then (1 : Rat) else 0)=(mass xs P : Rat):=by
  induction xs with
  | nil=>simp [ratSum,mass]
  | cons a xs ih =>
    rw [ratSum_cons,ih]
    unfold mass
    rw [List.countP_cons]
    by_cases h : P a
    · simp only [if_pos h,decide_eq_true h,Rat.natCast_add]
      grind
    · simp only [if_neg h,decide_eq_false h]
      grind
theorem mass_fiber_eq_mul_allTables {xs : List World} {S : List Query}
    (hbal : ∀ q ∈ S,Balanced xs q) (z g₀ : World) (P : World→ Prop) :
    mass xs (fun g=>maskOut S z g=maskOut S z g₀ ∧ P g) =
      mass xs (fun g=>g=g₀) * mass (allTables g₀ S) P:=by
  have hr:=ratSum_fiber_eq_mul_allTables hbal z g₀ (fun g=>if P g then (1 : Rat) else 0)
  rw [ratSum_ind_eq_mass,ratSum_ind_eq_mass] at hr
  have hl : mass (filterP xs (fun g=>maskOut S z g=maskOut S z g₀)) P =
      mass xs (fun g=>maskOut S z g=maskOut S z g₀ ∧ P g):=by
    rw [mass_eq_filterP_length,filterP_and_eq,← mass_eq_filterP_length]
  rw [hl,← Rat.natCast_mul] at hr
  exact Rat.natCast_inj.mp hr
theorem mass_le_of_balanced {xs : List World} {S : List Query}
    (hbal : ∀ q ∈ S,Balanced xs q) (P : World→ Prop) (K C : Nat)
    (bound : ∀ g₀ ∈ xs,K * mass (allTables g₀ S) P ≤ C * (allTables g₀ S).length) :
    K * mass xs P ≤ C * xs.length:=by
  let z : World:=fun _=>0
  have hstrat : ∀ u,K * mass xs (fun g=>maskOut S z g=u∧P g) ≤
      C * mass xs (fun g=>maskOut S z g=u):=by
    intro u
    by_cases hex : ∃ g₀ ∈ xs,maskOut S z g₀ = u
    · obtain ⟨g₀,hg₀,rfl⟩:=hex
      rw [mass_fiber_eq_mul_allTables hbal z g₀ P]
      have hlen : mass xs (fun g=>maskOut S z g=maskOut S z g₀) =
          mass xs (fun g=>g=g₀) * (allTables g₀ S).length:=by
        have h:=mass_fiber_eq_mul_allTables hbal z g₀ (fun _=>True)
        have heq : mass xs (fun g=>maskOut S z g=maskOut S z g₀ ∧ True) =
            mass xs (fun g=>maskOut S z g=maskOut S z g₀) :=
          mass_congr _ _ _ (fun _=>by simp)
        rw [heq,mass_true] at h
        exact h
      rw [hlen,Nat.mul_left_comm K,Nat.mul_left_comm C]
      exact Nat.mul_le_mul_left _ (bound g₀ hg₀)
    · have h0 : mass xs (fun g=>maskOut S z g=u∧P g)=0:=by
        rw [mass_congr_mem xs (Q:=fun _=>False)]
        · exact mass_false xs
        intro g hg
        simp only [iff_false,not_and]
        intro hu _
        exact hex ⟨g,hg,hu⟩
      rw [h0,Nat.mul_zero]
      exact Nat.zero_le _
  let atS:=fun bs : List World=>fun Q : World→ Prop=>fun g=>maskOut S z g ∈ bs∧Q g
  have claim : ∀ bs : List World,bs.Nodup→
      K * mass xs (atS bs P) ≤ C * mass xs (atS bs (fun _=>True)):=by
    intro bs
    induction bs with
    | nil =>
      intro _
      have h0 : mass xs (atS [] P)=0:=by
        rw [mass_congr xs _ (fun _=>False) (fun _=>by simp [atS])]
        exact mass_false xs
      rw [h0,Nat.mul_zero]
      exact Nat.zero_le _
    | cons u bs ih =>
      intro nd
      obtain ⟨no,tail⟩:=List.nodup_cons.mp nd
      have step (Q : World→ Prop) :
          mass xs (atS (u :: bs) Q) =
            mass xs (fun g=>maskOut S z g=u∧Q g) + mass xs (atS bs Q):=by
        rw [← mass_sum xs (fun g=>maskOut S z g=u∧Q g) (atS bs Q)
          (fun _ h1 h2=>no (h1.1 ▸ h2.1))]
        apply mass_congr
        intro g
        simp [atS,or_and_right]
      rw [step,step,Nat.mul_add,Nat.mul_add]
      refine Nat.add_le_add ?_ (ih tail)
      have ht : mass xs (fun g=>maskOut S z g=u∧True) =
          mass xs (fun g=>maskOut S z g=u) :=
        mass_congr _ _ _ (fun _=>by simp)
      rw [ht]
      exact hstrat u
  obtain ⟨bs,nd,all⟩:=Counts.names (xs.map (maskOut S z))
  have eqP : mass xs (atS bs P)=mass xs P :=
    mass_congr_mem xs (fun g hg=>by
      simp [atS,all (maskOut S z g) (List.mem_map.mpr ⟨g,hg,rfl⟩)])
  have eqT : mass xs (atS bs (fun _=>True))=xs.length:=by
    rw [mass_congr_mem xs (Q:=fun _=>True) (fun g hg=>by
      simp [atS,all (maskOut S z g) (List.mem_map.mpr ⟨g,hg,rfl⟩)]),mass_true]
  simpa only [eqP,eqT] using claim bs nd
theorem ratSum_perm {α : Type} {xs ys : List α} (h : xs.Perm ys) (w : α → Rat) :
    ratSum xs w=ratSum ys w:=by
  induction h with
  | nil=>rfl
  | cons a _ ih=>rw [ratSum_cons,ratSum_cons,ih]
  | swap a b l =>
    rw [ratSum_cons,ratSum_cons,ratSum_cons,ratSum_cons]
    grind
  | trans _ _ ih1 ih2=>exact ih1.trans ih2
theorem ratSum_map {α β : Type} (xs : List α) (f : α → β) (w : β → Rat) :
    ratSum (xs.map f) w=ratSum xs (fun a=>w (f a)):=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>rw [List.map_cons,ratSum_cons,ratSum_cons,ih]
theorem ratSum_rebind_eq {S : List Query} {w : World→ Rat}
    (dep : DependsOnlyOn S w) (z₁ z₂ : World) :
    ratSum (allTables z₁ S) w=ratSum (allTables z₂ S) w:=by
  rw [← ratSum_perm (allTables_rebind_perm S z₁ z₂) w,ratSum_map]
  apply ratSum_congr
  intro g _
  exact (dep g (rebind S z₂ g) (fun y hy=>by simp [rebind,hy])).symm
theorem ratSum_of_subsupport {P S : List Query} (sub : P ⊆ S)
    {w : World→ Rat} (dep : DependsOnlyOn P w) (B : Rat) (z₀ g₀ : World)
    (bound : ratSum (allTables z₀ P) w ≤ B * ((allTables z₀ P).length : Rat)) :
    ratSum (allTables g₀ S) w ≤ B * ((allTables g₀ S).length : Rat):=by
  have hbal : ∀ q ∈ P,Balanced (allTables g₀ S) q :=
    fun q hq=>Support.balanced g₀ (sub hq)
  apply ratSum_le_of_balanced hbal w B
  intro h₀ _
  rw [ratSum_rebind_eq dep h₀ z₀,allTables_length_eq P h₀ z₀]
  exact bound
def liftInv (π : Query→ Query) (g : World) : World:=fun q=>g (π q)
theorem liftInv_involutive {π : Query→ Query} (hinv : ∀ q,π (π q)=q) (g : World) :
    liftInv π (liftInv π g)=g:=by
  funext q
  simp [liftInv,hinv]
theorem liftInv_allTables_perm {S : List Query} {π : Query→ Query}
    (hinv : ∀ q,π (π q)=q) (hmem : ∀ q,π q ∈ S ↔ q ∈ S) (z₀ : World) :
    ((allTables z₀ S).map (liftInv π)).Perm (allTables (liftInv π z₀) S):=by
  have nd : ((allTables z₀ S).map (liftInv π)).Nodup:=by
    rw [List.Nodup,List.pairwise_map]
    exact (allTables_nodup z₀ S).imp_of_mem fun _ _ ne eq=>by
      have h:=congrArg (liftInv π) eq
      rw [liftInv_involutive hinv,liftInv_involutive hinv] at h
      exact ne h
  apply (List.perm_ext_iff_of_nodup nd (allTables_nodup (liftInv π z₀) S)).mpr
  intro g
  rw [List.mem_map]
  constructor
  · rintro ⟨h,hh,rfl⟩
    apply (complete (liftInv π z₀) S _).mpr
    intro y hy
    have hpy : π y ∉ S:=fun m=>hy ((hmem y).mp m)
    exact (complete z₀ S h).mp hh (π y) hpy
  · intro hg
    refine ⟨liftInv π g,?_,liftInv_involutive hinv g⟩
    apply (complete z₀ S _).mpr
    intro y hy
    have hpy : π y ∉ S:=fun m=>hy ((hmem y).mp m)
    have h1:=(complete (liftInv π z₀) S g).mp hg (π y) hpy
    simpa [liftInv,hinv] using h1
theorem ratSum_liftInv_eq {S : List Query} {π : Query→ Query}
    (hinv : ∀ q,π (π q)=q) (hmem : ∀ q,π q ∈ S ↔ q ∈ S)
    {w : World→ Rat} (dep : DependsOnlyOn S w) (z₀ : World) :
    ratSum (allTables z₀ S) (fun g=>w (liftInv π g))=ratSum (allTables z₀ S) w:=by
  rw [← ratSum_map,ratSum_perm (liftInv_allTables_perm hinv hmem z₀),
    ratSum_rebind_eq dep (liftInv π z₀) z₀]
end A156.TopSep
end
end
section
noncomputable section
namespace A156.P2.FreshFail
open A156.Trace A156.Frequency A156.Window A156.Paid A156.Sampling A156.Finite
open A156.Flow A156.Detach A156.Frozen A156.Support A156.Supply A156.TopSep
open A156.Offer A156.OfferFresh A156.OfferCheck A156.Numbers
open A156.P2 A156.P2.Wire A156.P2.Hard
open scoped Classical
attribute [local irreducible] Frozen.advance Frozen.ownerShape Frozen.htShape Flow.search
theorem num_lt_a156pL_mul_den : ∀ l : Layer,
  (Numbers.num l : Rat) < a156pL l * (Numbers.den l : Rat):=by
 decide +kernel
theorem den_pos (l : Layer) : 0 < Numbers.den l :=
 (Numbers.leaf l).1
theorem den_rat_pos (l : Layer) : (0 : Rat) < (Numbers.den l : Rat):=by
 have h:=den_pos l
 exact Rat.natCast_pos.mpr h
theorem num_div_den_lt_a156pL (l : Layer) :
  (Numbers.num l : Rat) / (Numbers.den l : Rat) < a156pL l:=by
 have hd : (0 : Rat) < (Numbers.den l : Rat):=den_rat_pos l
 have hne : (Numbers.den l : Rat) ≠ 0:=by grind
 have hinv : (0 : Rat) < ((Numbers.den l : Rat))⁻¹ := Rat.inv_pos.mpr hd
 have hlt:=Rat.mul_lt_mul_of_pos_right (num_lt_a156pL_mul_den l) hinv
 rw [Rat.div_def]
 have hr : a156pL l * (Numbers.den l : Rat) * ((Numbers.den l : Rat))⁻¹ = a156pL l:=by
  rw [Rat.mul_assoc,Rat.mul_inv_cancel _ hne,Rat.mul_one]
 rwa [hr] at hlt
theorem num_div_den_le_a156pL (l : Layer) :
  (Numbers.num l : Rat) / (Numbers.den l : Rat) ≤ a156pL l :=
 Rat.le_of_lt (num_div_den_lt_a156pL l)
theorem failLe_of_den_num {A : Type} {p : Plan Query Answer (Option A)} {xs : List World}
    {l : Layer} (h : Numbers.den l * failMass p xs ≤ Numbers.num l * xs.length) :
    failLe p xs (a156pL l):=by
  unfold failLe
  have hd : (0 : Rat) < (Numbers.den l : Rat):=den_rat_pos l
  have hne : (Numbers.den l : Rat) ≠ 0:=by grind
  have hinv_nn : (0 : Rat) ≤ ((Numbers.den l : Rat))⁻¹ := by
    have:=Rat.inv_pos.mpr hd; grind
  have hrat : (Numbers.den l : Rat) * (failMass p xs : Rat) ≤
      (Numbers.num l : Rat) * (xs.length : Rat):=by
    rw [← Rat.natCast_mul,← Rat.natCast_mul]
    exact Rat.natCast_le_natCast.mpr h
  have hstep1 : (failMass p xs : Rat) ≤
      ((Numbers.num l : Rat) / (Numbers.den l : Rat)) * (xs.length : Rat):=by
    have hm:=Rat.mul_le_mul_of_nonneg_left hrat hinv_nn
    rw [← Rat.mul_assoc,Rat.inv_mul_cancel _ hne,Rat.one_mul] at hm
    rw [Rat.div_def]
    have heq : ((Numbers.den l : Rat))⁻¹ * ((Numbers.num l : Rat) * (xs.length : Rat)) =
        (Numbers.num l : Rat) * ((Numbers.den l : Rat))⁻¹ * (xs.length : Rat):=by
      rw [← Rat.mul_assoc,Rat.mul_comm ((Numbers.den l : Rat))⁻¹ (Numbers.num l : Rat)]
    rwa [heq] at hm
  have hstep2 : ((Numbers.num l : Rat) / (Numbers.den l : Rat)) * (xs.length : Rat) ≤
      a156pL l * (xs.length : Rat) :=
    Rat.mul_le_mul_of_nonneg_right (num_div_den_le_a156pL l) Rat.natCast_nonneg
  exact Rat.le_trans hstep1 hstep2
private theorem posOf_eq_qTree_mod (q : Query) : posOf q=qTree q % 2 ^ 40:=by
 unfold posOf qTree Flow.value
 have hdvd : (2 ^ 40 : Nat) ∣ 2 ^ 64:=⟨2 ^ 24,by decide⟩
 rw [Nat.mod_mod_of_dvd _ hdvd]
theorem private_layer0_iff_isFQ1 (sk : Secret) (msg : Message) (p : Position) (q : Query) :
  Private p 0 q ↔ (flowQueryLayout1 sk msg).isFQ p q:=by
 simp only [Private,↓reduceIte,flowQueryLayout1,flowQueryLayout,posOf_eq_qTree_mod]
 rfl
theorem lower_succ_eq (v : Fin 3) :
  Frozen.lower ⟨v.val + 1,by omega⟩=⟨v.val,by omega⟩ :=
 Fin.ext (by simp [Frozen.lower])
theorem layer_succ_ne_zero (v : Fin 3) : (⟨v.val + 1, by omega⟩ : Layer) ≠ 0 := by
  intro h
  have hv:=congrArg Fin.val h
  simp at hv
theorem private_layer_pos_iff_isTQ1 (sk : Secret) (msg : Message) (v : Fin 3)
  (p : Position) (q : Query) :
  Private p ⟨v.val + 1,by omega⟩ q ↔ (flowQueryLayout1 sk msg).isTQ v p q:=by
 simp only [Private,if_neg (layer_succ_ne_zero v),lower_succ_eq v,
  flowQueryLayout1,flowQueryLayout]
 rfl
theorem privQueries_balanced_of_isFQ1 {sk : Secret} {msg : Message} {p : Position}
    {xs : List World} (hbal : ∀ q,(flowQueryLayout1 sk msg).isFQ p q→ Balanced xs q) :
    ∀ q ∈ privQueries p 0,Balanced xs q:=fun q hq =>
  hbal q ((private_layer0_iff_isFQ1 sk msg p q).mp ((mem_privQueries_iff p 0 q).mp hq))
theorem privQueries_balanced_of_isTQ1 {sk : Secret} {msg : Message} {v : Fin 3}
    {p : Position} {xs : List World}
    (hbal : ∀ q,(flowQueryLayout1 sk msg).isTQ v p q→ Balanced xs q) :
    ∀ q ∈ privQueries p ⟨v.val + 1,by omega⟩,Balanced xs q:=fun q hq =>
  hbal q ((private_layer_pos_iff_isTQ1 sk msg v p q).mp
    ((mem_privQueries_iff p ⟨v.val + 1,by omega⟩ q).mp hq))
theorem not_private_wotsKey (p : Position) (l : Layer) (pair : Pair) :
  ¬ Private p l (wotsKey p l pair) :=
 not_private_of_tag (by rw [← qTag_eq_detach_tag,wotsKey_qTag]; decide)
theorem paused_pull_run (k : Key) (p : Position) (l : Layer) (x : Material)
   (b : Basis) (cur : Cursor) :
   (pull k p l {x with paused:=some (b,cur)}).run =
     link (advance cur).run fun found =>
       .done (found.map fun y=>(pause {x with paused:=some (b,cur)} b y.1 y.2,nodes y.2)) :=
 rfl
theorem ownerCursor_eq_ownerInitCursor (p : Position) (f : Forest) :
  ownerCursor p f=ownerInitCursor p (ownerPairs f):=rfl
theorem treeCursor_eq_treeInitCursor (v : Fin 3) (p : Position) (rs : List Row) :
   treeCursor ⟨v.val, by omega⟩ (treeAt p ⟨v.val, by omega⟩) (rs.map Row.node) =
     treeInitCursor ⟨v.val + 1,by omega⟩ p (rs.map Row.node):=by
 unfold treeInitCursor treeCursor
 rw [lower_succ_eq v]
def fixedStream (p : Position) (l : Layer) (nd : Node) (c₀ : Cursor) : Offer.Stream where
 node _:=nd
 key i g:=wotsKey p l ((cursorPair c₀ g i).getD (0,0))
 issued i g:=(cursorPair c₀ g i).isSome=true
def fixedHistory (c₀ : Cursor) (g : World) : Nat→ List Pair
 | 0=>[]
 | i + 1=>(cursorPair c₀ g i).getD (0,0) :: fixedHistory c₀ g i
private theorem fixedHistory_prior_mem (c₀ : Cursor) (g : World) {i j : Nat} (h : j < i) :
    (cursorPair c₀ g j).getD (0,0) ∈ fixedHistory c₀ g i:=by
  induction i with
  | zero=>omega
  | succ i ih =>
    rw [fixedHistory]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | lt
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih lt)
private theorem fixedCursor_safe {c₀ : Cursor} (hsafe : OfferFresh.Safe [] c₀) (g : World) :
    ∀ i c,cursorStep c₀ g i=some c→ OfferFresh.Safe (fixedHistory c₀ g i) c
  | 0,c,hc=>by
    rw [cursorStep] at hc
    cases hc
    exact hsafe
  | i + 1,c,hc=>by
    rw [cursorStep] at hc
    cases hprev : cursorStep c₀ g i with
    | none=>simp [hprev] at hc
    | some prev =>
      have ok:=OfferFresh.advance_safe g prev (fixedCursor_safe hsafe g i prev hprev)
      cases ha : eval g (advance prev) with
      | none=>simp [hprev,ha] at hc
      | some pair =>
        rcases pair with ⟨nxt,z⟩
        rw [ha,OfferFresh.Output] at ok
        simp only [hprev,Option.bind_some,ha,Option.map_some,Option.some.injEq] at hc
        subst c
        rw [fixedHistory,cursorPair,hprev,Option.bind_some,ha]
        exact ok.2
private theorem fixedPair_fresh {c₀ : Cursor} (hsafe : OfferFresh.Safe [] c₀) (g : World)
    (i : Nat) (hiss : (cursorPair c₀ g i).isSome=true) :
    (cursorPair c₀ g i).getD (0,0) ∉ fixedHistory c₀ g i:=by
  rw [cursorPair] at hiss ⊢
  cases hc : cursorStep c₀ g i with
  | none=>simp [hc] at hiss
  | some prev =>
    have ok:=OfferFresh.advance_safe g prev (fixedCursor_safe hsafe g i prev hc)
    cases ha : eval g (advance prev) with
    | none=>simp [hc,ha] at hiss
    | some pair =>
      rcases pair with ⟨nxt,z⟩
      rw [ha,OfferFresh.Output] at ok
      rw [Option.bind_some,ha]
      exact ok.1
theorem fixedStream_fresh {p : Position} {l : Layer} {nd : Node} {c₀ : Cursor}
    (hsafe : OfferFresh.Safe [] c₀) {g : World} {i j : Nat}
    (hiss : (cursorPair c₀ g i).isSome=true) (hlt : j < i) :
    (fixedStream p l nd c₀).key j g ≠ (fixedStream p l nd c₀).key i g:=by
  intro eq
  have both:=(Offer.key_equivalence p p l l _ _).mp eq
  refine fixedPair_fresh hsafe g i hiss ?_
  rw [← both.2]
  exact fixedHistory_prior_mem c₀ g hlt
private theorem cursorPair_eq_of_reads {ok : Query→ Prop} {c₀ : Cursor}
    (hc₀ : Supply.CursorReads ok c₀) {g h : World} (eq : ∀ x,ok x→ h x=g x) (k : Nat) :
    cursorPair c₀ h k=cursorPair c₀ g k:=by
  obtain ⟨hstep,hread⟩:=cursorStep_reads_and_eq hc₀ eq k
  rw [cursorPair,cursorPair,hstep]
  cases hck : cursorStep c₀ g k with
  | none=>rfl
  | some c =>
    simp only [Option.bind_some]
    rw [eval_eq_of_reads eq (Supply.advance_reads (hread c hck))]
theorem fixedStream_fair {p : Position} {l : Layer} {nd : Node} {c₀ : Cursor}
    {xs : List World} (hsafe : OfferFresh.Safe [] c₀)
    (hreads : Supply.CursorReads (Private p l) c₀)
    (hcov : ∀ pair,Balanced xs (wotsKey p l pair)) (N : Nat) :
    Offer.Fair xs (fun _=>True) l (fixedStream p l nd c₀) N:=by
  intro i _ j F hpath g hg
  let s:=fixedStream p l nd c₀
  refine ⟨hcov _,fun a b => ?_⟩
  let q:=s.key i g
  let h:=swap q a b g
  have hpriv_eq : ∀ x,Private p l x→ h x=g x:=by
    intro x hx
    have hne : x ≠ q:=fun e=>not_private_wotsKey p l _ (e ▸ hx)
    simp only [h,swap,put,if_neg hne]
  have hpair_eq : ∀ k,cursorPair c₀ h k=cursorPair c₀ g k:=fun k =>
    cursorPair_eq_of_reads hreads hpriv_eq k
  have hkey_eq : ∀ k,s.key k h=s.key k g:=fun k=>by
    simp only [s,fixedStream,hpair_eq k]
  have hiss_eq : ∀ k,s.issued k h ↔ s.issued k g:=fun k=>by
    simp only [s,fixedStream,hpair_eq k]
  have hverd_eq : ∀ k < i,verdict s l k h=verdict s l k g:=by
    intro k hk
    have hne : s.key k g ≠ q:=fixedStream_fresh hsafe hg.2 hk
    have hans : h (s.key k h)=g (s.key k g):=by
      rw [hkey_eq k]
      simp only [h,swap,put,if_neg hne]
    by_cases hi : s.issued k g
    · have hi' : s.issued k h := (hiss_eq k).mpr hi
      unfold verdict
      rw [if_pos hi',if_pos hi]
      unfold Offer.raw
      rw [hans]
      rfl
    · have hi' : ¬ s.issued k h := fun hh => hi ((hiss_eq k).mp hh)
      unfold verdict
      rw [if_neg hi',if_neg hi]
  have hFh : F h:=Offer.earlier hpath hg.1 (fun _=>trivial) hverd_eq
  have htag : Offer.tag s i h=Offer.tag s i g:=by
    simp only [Offer.tag,hkey_eq i]
    rfl
  exact ⟨⟨hFh,(hiss_eq i).mpr hg.2⟩,htag⟩
theorem paused_search_supply (k : Key) (p : Position) (l : Layer) (nd : Node)
   (c₀ : Cursor) (g : World) (b : Basis) :
   ∀ n i j (x : Material) (c : Cursor),
     cursorStep c₀ g i=some c→
     (∀ m < n,(cursorPair c₀ g (i + m)).isSome=true)→
     Offer.Supply (fun u=>(pull k p l u).run) p l (fixedStream p l nd c₀) g n i j
       {x with paused:=some (b,c)}
 | 0,_,_,_,_,_,_=>trivial
 | _ + 1,_,0,_,_,_,_=>trivial
 | n + 1,i,j + 1,x,c,hstep,hall=>by
   rw [Offer.Supply]
   have hiss : (cursorPair c₀ g i).isSome=true:=by
     simpa only [Nat.add_zero] using hall 0 (Nat.zero_lt_succ n)
   have hpair_eq : cursorPair c₀ g i=(eval g (advance c)).map (fun z=>nodes z.2):=by
     rw [cursorPair,hstep,Option.bind_some]
   cases ha : eval g (advance c) with
   | none =>
     rw [hpair_eq,ha] at hiss
     simp at hiss
   | some y =>
     rcases y with ⟨c',pk⟩
     have hpair_val : cursorPair c₀ g i=some (nodes pk):=by
       rw [hpair_eq,ha]; rfl
     have hpull_val : (play g (pull k p l {x with paused:=some (b,c)}).run).2 =
         some (pause {x with paused := some (b, c)} b c' pk, nodes pk) := by
       rw [paused_pull_run,play_link]
       change (play g (.done ((eval g (advance c)).map
         (fun y=>(pause {x with paused:=some (b,c)} b y.1 y.2,nodes y.2))))).2=_
       rw [ha]
       rfl
     have hkey : wotsKey p l (nodes pk)=(fixedStream p l nd c₀).key i g:=by
       simp only [fixedStream,hpair_val,Option.getD_some]
     have hstep' : cursorStep c₀ g (i + 1) = some c' := by
       rw [cursorStep,hstep,Option.bind_some,ha]; rfl
     have hall' : ∀ m < n, (cursorPair c₀ g ((i + 1) + m)).isSome = true := fun m hm => by
       have hidx : (i + 1) + m=i + (m + 1):=by omega
       rw [hidx]
       exact hall (m + 1) (Nat.succ_lt_succ hm)
     refine ⟨hiss, pause {x with paused := some (b, c)} b c' pk, nodes pk, hpull_val, hkey, ?_, ?_⟩
     · intro _
       exact paused_search_supply k p l nd c₀ g b n (i + 1) (j + 1)
         {x with paused := some (b, c), pick := pk} c' hstep' hall'
     · intro _
       exact paused_search_supply k p l nd c₀ g b n (i + 1) j
         {x with paused := some (b, c), pick := pk} c' hstep' hall'
theorem paused_search_loss_of_fullCap (k : Key) (p : Position) (l : Layer) (nd : Node)
  (x : Material) (b : Basis) (c₀ : Cursor) (g : World)
  (hfull : cursorSupply c₀ g (limit l)=limit l)
  (hfail : (play g (search (fun u=>(pull k p l u).run) p l nd (limit l) 13
   {x with paused:=some (b,c₀)})).2=none) :
  Offer.loss (Offer.verdict (fixedStream p l nd c₀) l) (limit l) 0 14 g:=by
 have hspec:=cursorSupply_spec c₀ g (limit l)
 have hall : ∀ m < limit l,(cursorPair c₀ g (0 + m)).isSome=true:=fun m hm=>by
  rw [Nat.zero_add]
  exact hspec.2.1 m (hfull.symm ▸ hm)
 have hsup:=paused_search_supply k p l nd c₀ g b (limit l) 0 14 x c₀ rfl hall
 exact Offer.search_loss (s:=fixedStream p l nd c₀) hsup (Nat.le_refl (limit l)) hfail
theorem paused_search_den_num_of_supply (k : Key) (p : Position) (l : Layer) (nd : Node)
   (x : Material) (b : Basis) (c₀ : Cursor) (xs : List World)
   (hsafe : OfferFresh.Safe [] c₀)
   (hreads : Supply.CursorReads (Private p l) c₀)
   (hcov : ∀ pair,Balanced xs (wotsKey p l pair))
   (hpriv : ∀ q ∈ privQueries p l,Balanced xs q)
   (hsup : ∀ g₀ ∈ xs,
     2 ^ OfferCheck.spare true l *
       mass (allTables g₀ (privQueries p l)) (fun g=>cursorSupply c₀ g (limit l) < limit l) ≤
       (allTables g₀ (privQueries p l)).length) :
   Numbers.den l *
     failMass (search (fun u=>(pull k p l u).run) p l nd (limit l) 13
       {x with paused:=some (b,c₀)}) xs ≤
     Numbers.num l * xs.length:=by
 let s:=fixedStream p l nd c₀
 let Pfail : World → Prop := fun g =>
   (play g (search (fun u=>(pull k p l u).run) p l nd (limit l) 13
     {x with paused:=some (b,c₀)})).2=none
 let Ploss : World→ Prop:=Offer.loss (Offer.verdict s l) (limit l) 0 14
 let Pshort : World→ Prop:=fun g=>cursorSupply c₀ g (limit l) < limit l
 have hfair : Offer.Fair xs (fun _=>True) l s (limit l) :=
   fixedStream_fair hsafe hreads hcov (limit l)
 have hrun0:=Offer.run_bound (Offer.law hfair) (n:=limit l) (i:=0) (j:=14)
   (by omega) Offer.Path.start
 have hlen : mass xs (fun _=>True)=xs.length:=mass_true xs
 have hloss_eq : mass xs (fun g=>True∧Ploss g)=mass xs Ploss :=
   mass_congr xs _ _ (fun _=>⟨And.right,fun h=>⟨trivial,h⟩⟩)
 rw [hlen,hloss_eq] at hrun0
 have hrun : Offer.val l (OfferCheck.horizon true l) 14 xs.length (mass xs Ploss):=hrun0
 have hbad : failMass (search (fun u=>(pull k p l u).run) p l nd (limit l) 13
     {x with paused:=some (b,c₀)}) xs ≤ mass xs Ploss + mass xs Pshort:=by
   change mass xs Pfail ≤ mass xs Ploss + mass xs Pshort
   rw [← Counts.split (xs:=xs) Pfail (fun g=>cursorSupply c₀ g (limit l)=limit l)]
   refine Nat.add_le_add ?_ ?_
   · exact Counts.mono fun g hg =>
       paused_search_loss_of_fullCap k p l nd x b c₀ g hg.2 hg.1
   · exact Counts.mono fun g hg=>by
       have hle:=(cursorSupply_spec c₀ g (limit l)).1
       exact Nat.lt_of_le_of_ne hle hg.2
 have hrare : 2 ^ OfferCheck.spare true l * mass xs Pshort ≤ xs.length:=by
   simpa only [Nat.one_mul] using
     mass_le_of_balanced hpriv Pshort (2 ^ OfferCheck.spare true l) 1 (fun g₀ hg₀ => by
       rw [Nat.one_mul]
       exact hsup g₀ hg₀)
 exact OfferCheck.billed (f:=true) (l:=l) hrun hbad hrare
end A156.P2.FreshFail
end
end
section
noncomputable section
namespace A156.TopSep
open A156.Flow A156.Window A156.Trace A156.Frequency A156.Sampling
open A156.Support A156.Supply A156.Frozen A156.Detach A156.Paid
open A156.P2 A156.P2.Wire A156.P2.Hard
open scoped Classical
attribute [local irreducible] Frozen.choose topMatch
def PrivateTop (q : Query) : Prop :=
 q.1=0∧Detach.tag q=0∧kindOf q=3∧layerOf q=3∧treeOf q=0
def privTop : List Query :=
 oneBlocks.filter (fun q=>decide (PrivateTop q))
theorem mem_privTop_iff (q : Query) : q ∈ privTop ↔ PrivateTop q:=by
 simp only [privTop,List.mem_filter,decide_eq_true_eq,mem_oneBlocks_iff]
 exact ⟨And.right,fun h=>⟨h.1,h⟩⟩
theorem privateTop_isTopQ1 (sk : Secret) (msg : Message) {q : Query}
    (h : PrivateTop q) : (flowQueryLayout1 sk msg).isTopQ q :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
theorem privTop_balanced_of_isTopQ1 {sk : Secret} {msg : Message} {xs : List World}
    (hbal : ∀ q,(flowQueryLayout1 sk msg).isTopQ q→ Balanced xs q) :
    ∀ q ∈ privTop,Balanced xs q :=
  fun q hq=>hbal q (privateTop_isTopQ1 sk msg ((mem_privTop_iff q).mp hq))
theorem privTop_subset_domain {M : Type} (s : Signer M) (sk : Secret) (u : Verifier) :
    privTop ⊆ Support.domain s sk u:=by
  intro q hq
  have hpriv:=(mem_privTop_iff q).mp hq
  rcases q with ⟨n,v⟩
  have hn : n=0:=hpriv.1
  subst hn
  exact Support.one_block s sk u v
theorem privTop_subset_cells (pack : Packer) (sk : Secret) (u : Verifier) :
  privTop ⊆ Shared.cells pack sk u :=
 fun _ h=>List.mem_append.mpr (.inl (privTop_subset_domain _ _ _ h))
theorem topRows_off_privateTop (k : Key) :
  Reads (fun q => ¬ PrivateTop q) (topRows k):=by
 have hplain:=topRows_reads_plain1 0 0 k
 exact weaker hplain fun q hq hpriv =>
  (flowQueryLayout1 0 0).plain_not_top q hq (privateTop_isTopQ1 0 0 hpriv)
theorem topRows_eq_outside_top {g h : World} (eq : AgreeOutside privTop g h) (k : Key) :
    play h (topRows k)=play g (topRows k) :=
  (play_eq_iff (topRows k) g h).mpr fun q hq =>
    eq q (fun hm=>topRows_off_privateTop k g q hq ((mem_privTop_iff q).mp hm))
theorem treeCtx_top_reads_privateTop (rows : List Node) :
  CtxReads PrivateTop (treeCtx 3 0 rows):=by
 intro k i n x y
 apply read_hash
 refine ⟨circuit_fst_ne_two (by decide) ..,Detach.circuit_tag ..,?_⟩
 simp [circuit_kind,circuit_layer,circuit_tree]
theorem topMatch_reads_privateTop (rows : List Node) :
  Reads PrivateTop (topMatch rows).run:=by
 unfold topMatch
 exact Supply.searchM_reads (treeCtx_top_reads_privateTop rows) (htShape 3) (ht 3)
theorem topMatch_play_depends_only_on_privTop (rows : List Node) :
  DependsOnlyOn privTop (fun g=>play g (topMatch rows).run):=by
 intro g h eq
 exact (play_eq_iff (topMatch rows).run g h).mpr fun q hq =>
  eq q ((mem_privTop_iff q).mpr (topMatch_reads_privateTop rows g q hq))
theorem blocks_eq_of_play_eq {A : Type} {p : Job A} {g h : World}
    (hp : play h p=play g p) : blocks (play h p).1=blocks (play g p).1 :=
  congrArg (fun x=>blocks x.1) hp
theorem topMatch_blocks_depends_only_on_privTop (rows : List Node) :
  DependsOnlyOn privTop (fun g=>blocks (play g (topMatch rows).run).1) :=
 fun g h eq=>blocks_eq_of_play_eq (topMatch_play_depends_only_on_privTop rows g h eq)
theorem link_done_snd_eq {A B : Type} (g : World) (p : Job B) (a : A) :
    (play g (link p (fun b=>Plan.done (a,b)))).2.2=(play g p).2:=by
  rw [link_result,done_result]
theorem choose_eval_eq_none (g : World) (rows : List Node) :
  eval g (Frozen.choose rows)=none ↔ eval g (topMatch rows)=none:=by
 unfold Frozen.choose
 rw [eval_bind,eval_pure]
 cases eval g (topMatch rows) <;> simp
theorem signer_chooseTop_eq (r : Renderer) (rs : List Node) :
  (Frozen.signer r).chooseTop rs=(Frozen.choose rs).run:=rfl
theorem noTop_iff_topMatch_none (r : Renderer) (sk : Secret) (g : World) :
  Physical.noTop (Frozen.signer r) sk g ↔
   eval g (topMatch (play g (topRows (seedOf sk))).2)=none:=by
 unfold Physical.noTop Flow.table Flow.choose
 rw [link_result,link_done_snd_eq,signer_chooseTop_eq]
 have h : ∀ (p : CoreJob (Option Top)),(play g p.run).2=eval g p:=fun _=>rfl
 rw [h]
 exact choose_eval_eq_none g (play g (topRows (seedOf sk))).2
theorem shared_topError_iff_topMatch_none (pack : Packer) (sk : Secret) (g : World) :
  Shared.topError pack sk g ↔
   eval g (topMatch (play g (topRows (seedOf sk))).2)=none :=
 noTop_iff_topMatch_none (renderWith pack default) sk g
def idxOf (q : Query) : Nat:=value q / 2^16 % 4096
def argOf (q : Query) : Nat:=value q / 2^28 % 32
def stepOf (q : Query) : Nat:=value q / 2^33 % 128
theorem circuit_idx (k l t i j s : Nat) (ns : List Node) :
  idxOf (circuit k l t i j s ns)=i % 4096:=by
 have hlow:=circuit_low128 k l t i j s ns
 have hh:=hdr_lt 0 k l i j s (hi ns)
 unfold idxOf
 have h1 : value (circuit k l t i j s ns) / 2^16 % 4096 =
   (value (circuit k l t i j s ns) % 2^128) / 2^16 % 4096:=by omega
 rw [h1,hlow]
 unfold hdr
 omega
theorem circuit_arg (k l t i j s : Nat) (ns : List Node) :
  argOf (circuit k l t i j s ns)=j % 32:=by
 have hlow:=circuit_low128 k l t i j s ns
 have hh:=hdr_lt 0 k l i j s (hi ns)
 unfold argOf
 have h1 : value (circuit k l t i j s ns) / 2^28 % 32 =
   (value (circuit k l t i j s ns) % 2^128) / 2^28 % 32:=by omega
 rw [h1,hlow]
 unfold hdr
 omega
theorem circuit_step (k l t i j s : Nat) (ns : List Node) :
  stepOf (circuit k l t i j s ns)=s % 128:=by
 have hlow:=circuit_low128 k l t i j s ns
 have hh:=hdr_lt 0 k l i j s (hi ns)
 unfold stepOf
 have h1 : value (circuit k l t i j s ns) / 2^33 % 128 =
   (value (circuit k l t i j s ns) % 2^128) / 2^33 % 128:=by omega
 rw [h1,hlow]
 unfold hdr
 omega
def isTopTip (k i : Nat) : Bool :=
 decide ((k=1∧i < 156)∨(k=2∧78 ≤ i∧i < 128))
def TopShapeOk : Tr→ Nat→ Nat→ Prop
 | .tip r,k,i=>r ≤ 128∧isTopTip k i=true
 | .join _ _ tl tr,k,i =>
  1 ≤ k∧k ≤ 9∧i < 4096∧isTopTip k i=false ∧
  TopShapeOk tl (k - 1) (2 * i)∧TopShapeOk tr (k - 1) (2 * i + 1)
theorem shape3_topShapeOk :
   ∀ (m d i : Nat),m ≤ 8→ (m=0→ i < 156)→ i < 2 ^ (8 - m)→
     TopShapeOk (shape 3 156 m d i) (m + 1) i:=by
 intro m
 induction m with
 | zero =>
   intro d i _ hi _
   simp only [shape,TopShapeOk,mNonce,R,isTopTip]
   exact ⟨by decide,decide_eq_true (Or.inl ⟨trivial,hi rfl⟩)⟩
 | succ m ih =>
   intro d i hm _ hi
   cases m with
   | zero =>
     simp only [shape]
     by_cases hge : 156 ≤ 2 * i
     · rw [if_pos ⟨trivial,hge⟩]
       simp only [TopShapeOk,mNonce,R,isTopTip]
       have hi128 : i < 128:=by simpa using hi
       exact ⟨by decide,decide_eq_true (Or.inr ⟨trivial,by omega,hi128⟩)⟩
     · rw [if_neg (fun h=>hge h.2)]
       have hi78 : i < 78:=by omega
       have hnt : isTopTip 2 i=false:=by
         simp only [isTopTip,decide_eq_false_iff_not]
         omega
       refine ⟨by omega,by omega,by omega,hnt,?_,?_⟩
       · exact ih (d + 1) (2 * i) (by omega) (fun _=>by omega) (by change 2 * i < 256; omega)
       · exact ih (d + 1) (2 * i + 1) (by omega) (fun _=>by omega) (by change 2 * i + 1 < 256; omega)
   | succ m' =>
     simp only [shape,Nat.succ_ne_zero,false_and,↓reduceIte]
     have hsub : 8 - (m' + 1 + 1) = 8 - (m' + 2) := by omega
     rw [hsub] at hi
     have hpow_le : 2 ^ (8 - (m' + 2)) ≤ 2 ^ 6 :=
       Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
     have hi64 : i < 64:=by
       have h64 : 2 ^ 6=64:=by decide
       omega
     have hnt : isTopTip (m' + 3) i = false := by
       simp only [isTopTip,decide_eq_false_iff_not]
       omega
     have hpow : 2 ^ (8 - (m' + 1)) = 2 ^ (8 - (m' + 2)) * 2 := by
       rw [show 8 - (m' + 1) = (8 - (m' + 2)) + 1 by omega, Nat.pow_succ]
     refine ⟨by omega,by omega,by omega,hnt,?_,?_⟩
     · exact ih (d + 1) (2 * i) (by omega) (fun h=>by omega) (by omega)
     · exact ih (d + 1) (2 * i + 1) (by omega) (fun h=>by omega) (by omega)
theorem htShape3_ok : TopShapeOk (htShape 3) (ht 3) 0:=by
 have h1 : htShape 3=shape 3 156 8 0 0:=by
  simp only [htShape,deep,ht]
 have h2 : ht 3=8 + 1:=rfl
 rw [h1,h2]
 exact shape3_topShapeOk 8 0 0 (Nat.le_refl _) (fun h=>by omega) (by decide)
def tipQuery (rows : List Node) (k i n : Nat) : Query :=
 let lv:=(treeCtx 3 0 rows).lv k i
 circuit 3 3 0 i (k - 1) n [lv.1,lv.2]
def swapPairQ (a b q : Query) : Query :=
 if q=a then b else if q=b then a else q
def remapTop (r₁ r₂ : List Node) (q : Query) : Query :=
 let k:=argOf q + 1
 let i:=idxOf q
 let n:=stepOf q
 if isTopTip k i then swapPairQ (tipQuery r₁ k i n) (tipQuery r₂ k i n) q else q
theorem tipQuery_privateTop (rows : List Node) (k i n : Nat) :
  PrivateTop (tipQuery rows k i n):=by
 unfold tipQuery
 refine ⟨circuit_fst_ne_two (by decide) ..,Detach.circuit_tag ..,?_⟩
 simp [circuit_kind,circuit_layer,circuit_tree]
theorem isTopTip_bounds {k i : Nat} (h : isTopTip k i=true) :
    1 ≤ k∧k ≤ 2∧i < 156:=by
  have hp:=of_decide_eq_true h
  rcases hp with ⟨rfl,hi⟩ | ⟨rfl,_,hi⟩ <;> omega
theorem tipQuery_fields (rows : List Node) {k i n : Nat}
    (htip : isTopTip k i=true) (hn : n < 128) :
    argOf (tipQuery rows k i n)=k - 1 ∧
    idxOf (tipQuery rows k i n)=i ∧
    stepOf (tipQuery rows k i n)=n:=by
  obtain ⟨hk1,hk2,hi⟩:=isTopTip_bounds htip
  unfold tipQuery
  rw [circuit_arg,circuit_idx,circuit_step]
  exact ⟨Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt hn⟩
theorem stepOf_lt (q : Query) : stepOf q < 128 :=
 Nat.mod_lt _ (by decide)
theorem remapTop_fields (r₁ r₂ : List Node) (q : Query) :
   argOf (remapTop r₁ r₂ q)=argOf q ∧
   idxOf (remapTop r₁ r₂ q)=idxOf q ∧
   stepOf (remapTop r₁ r₂ q)=stepOf q:=by
 unfold remapTop
 dsimp only
 split
 · rename_i htip
   have hn:=stepOf_lt q
   have h1:=tipQuery_fields r₁ htip hn
   have h2:=tipQuery_fields r₂ htip hn
   unfold swapPairQ
   split
   · exact ⟨by rw [h2.1]; omega,h2.2.1,h2.2.2⟩
   · split
     · exact ⟨by rw [h1.1]; omega,h1.2.1,h1.2.2⟩
     · exact ⟨rfl,rfl,rfl⟩
 · exact ⟨rfl,rfl,rfl⟩
theorem swapPairQ_involutive (a b q : Query) : swapPairQ a b (swapPairQ a b q)=q:=by
 unfold swapPairQ
 grind
theorem remapTop_involutive (r₁ r₂ : List Node) (q : Query) :
   remapTop r₁ r₂ (remapTop r₁ r₂ q)=q:=by
 have hf:=remapTop_fields r₁ r₂ q
 have houter : ∀ x,remapTop r₁ r₂ x =
     if isTopTip (argOf x + 1) (idxOf x) then
       swapPairQ (tipQuery r₁ (argOf x + 1) (idxOf x) (stepOf x))
         (tipQuery r₂ (argOf x + 1) (idxOf x) (stepOf x)) x
     else x:=fun _=>rfl
 rw [houter (remapTop r₁ r₂ q),hf.1,hf.2.1,hf.2.2,houter q]
 split
 · exact swapPairQ_involutive _ _ q
 · rfl
theorem remapTop_mem_privTop (r₁ r₂ : List Node) (q : Query) :
   remapTop r₁ r₂ q ∈ privTop ↔ q ∈ privTop:=by
 rw [mem_privTop_iff,mem_privTop_iff]
 unfold remapTop
 dsimp only
 split
 · rename_i htip
   unfold swapPairQ
   split
   · rename_i hq
     exact ⟨fun _=>hq ▸ tipQuery_privateTop r₁ ..,fun _=>tipQuery_privateTop r₂ ..⟩
   · split
     · rename_i hq
       exact ⟨fun _=>hq ▸ tipQuery_privateTop r₂ ..,fun _=>tipQuery_privateTop r₁ ..⟩
     · exact Iff.rfl
 · exact Iff.rfl
theorem remapTop_tip (r₁ r₂ : List Node) {k i n : Nat}
    (htip : isTopTip k i=true) (hn : n < 128) :
    remapTop r₁ r₂ (tipQuery r₁ k i n)=tipQuery r₂ k i n:=by
  obtain ⟨hk1,_,_⟩:=isTopTip_bounds htip
  have hf:=tipQuery_fields r₁ htip hn
  unfold remapTop
  dsimp only
  rw [hf.1,hf.2.1,hf.2.2,show k - 1 + 1=k by omega,if_pos htip]
  unfold swapPairQ
  rw [if_pos rfl]
theorem remapTop_join (r₁ r₂ : List Node) {k i : Nat}
    (hk1 : 1 ≤ k) (hk2 : k ≤ 9) (hi : i < 4096) (hnt : isTopTip k i=false)
    (x y : Node) :
    remapTop r₁ r₂ (circuit 3 3 0 i (k - 1) 0 [x,y])=circuit 3 3 0 i (k - 1) 0 [x,y]:=by
  unfold remapTop
  dsimp only
  rw [circuit_arg,circuit_idx,
    Nat.mod_eq_of_lt (show k - 1 < 32 by omega),
    Nat.mod_eq_of_lt hi,
    show k - 1 + 1=k by omega,hnt]
  exact if_neg Bool.false_ne_true
def SameTrace (π : Query→ Query) (g : World) {A : Type} (p₁ p₂ : CoreJob A) : Prop :=
  eval (liftInv π g) p₁ = eval g p₂ ∧
  blocks (play (liftInv π g) p₁.run).1=blocks (play g p₂.run).1
theorem sameTrace_pure {A : Type} (π : Query→ Query) (g : World) (x : A) :
    SameTrace π g (pure x) (pure x):=⟨rfl,rfl⟩
theorem sameTrace_bind {A B : Type} {π : Query→ Query} {g : World}
    {p₁ p₂ : CoreJob A} {k₁ k₂ : A→ CoreJob B}
    (hp : SameTrace π g p₁ p₂)
    (hk : SameTrace π g (k₁ (eval g p₂)) (k₂ (eval g p₂))) :
    SameTrace π g (p₁ >>= k₁) (p₂ >>= k₂):=by
  constructor
  · rw [eval_bind,eval_bind,hp.1]
    exact hk.1
  · change blocks (play (liftInv π g) (link p₁.run (fun v=>(k₁ v).run))).1 =
      blocks (play g (link p₂.run (fun v=>(k₂ v).run))).1
    rw [link_blocks,link_blocks,hp.2]
    change blocks _ + blocks (play (liftInv π g) (k₁ (eval (liftInv π g) p₁)).run).1 =
      blocks _ + blocks (play g (k₂ (eval g p₂)).run).1
    rw [hp.1,hk.2]
theorem sameTrace_hash {π : Query→ Query} {g : World}
    {b k l t i j s : Nat} {ns₁ ns₂ : List Node}
    (hπ : π (circuit k l t i j s ns₁)=circuit k l t i j s ns₂) :
    SameTrace π g (Frozen.hash b k l t i j s ns₁) (Frozen.hash b k l t i j s ns₂):=by
  constructor
  · simp only [Frozen.hash,eval_bind,eval_pure]
    change project b (liftInv π g (circuit k l t i j s ns₁)) =
      project b (g (circuit k l t i j s ns₂))
    rw [liftInv,hπ]
  · rw [coreJob_hash_blocks,coreJob_hash_blocks]
theorem sameTrace_fillM {π : Query→ Query} {g : World} (b : Nat)
    {nl₁ nl₂ nr₁ nr₂ : St→ CoreJob (Option VT × St)}
    (hl : ∀ s,SameTrace π g (nl₁ s) (nl₂ s))
    (hr : ∀ s,SameTrace π g (nr₁ s) (nr₂ s))
    (fuel : Nat) (h : Half) :
    SameTrace π g (fillM b nl₁ nr₁ fuel h) (fillM b nl₂ nr₂ fuel h):=by
  induction fuel generalizing h with
  | zero=>exact sameTrace_pure π g _
  | succ fuel ih =>
    rw [fillM,fillM]
    split
    · exact sameTrace_pure π g _
    · split
      · apply sameTrace_bind (hl h.l)
        rcases eval g (nl₂ h.l) with ⟨x,l'⟩
        cases x with
        | none=>exact sameTrace_pure π g _
        | some x=>exact ih _
      · apply sameTrace_bind (hr h.r)
        rcases eval g (nr₂ h.r) with ⟨y,r'⟩
        cases y with
        | none=>exact sameTrace_pure π g _
        | some y=>exact ih _
theorem sameTrace_nextM (r₁ r₂ : List Node) (g : World) :
   ∀ (t : Tr) (k i : Nat),TopShapeOk t k i→ ∀ (s : St),
     SameTrace (remapTop r₁ r₂) g
       (nextM (treeCtx 3 0 r₁) t k i s) (nextM (treeCtx 3 0 r₂) t k i s):=by
 intro t
 induction t with
 | tip r =>
   intro k i hok s
   obtain ⟨hr,htip⟩:=hok
   cases s with
   | join=>exact sameTrace_pure _ g _
   | tip seen =>
     rw [nextM,nextM]
     split
     · rename_i hlt
       apply sameTrace_bind
       · exact sameTrace_hash (remapTop_tip r₁ r₂ htip (by omega))
       · exact sameTrace_pure _ g _
     · exact sameTrace_pure _ g _
 | join b n tl tr ihl ihr =>
   intro k i hok s
   obtain ⟨hk1,hk2,hi,hnt,hl,hr⟩:=hok
   cases s with
   | tip=>exact sameTrace_pure _ g _
   | join seen l r xs ys q =>
     rw [nextM,nextM]
     split
     · apply sameTrace_bind
         (sameTrace_fillM b (ihl (k - 1) (2 * i) hl) (ihr (k - 1) (2 * i + 1) hr) _ _)
       rcases eval g (fillM b _ _ _ _) with ⟨okb,h⟩
       dsimp only
       cases okb with
       | false=>exact sameTrace_pure _ g _
       | true =>
         cases h.q with
         | nil=>exact sameTrace_pure _ g _
         | cons p q' =>
           apply sameTrace_bind
           · exact sameTrace_hash (remapTop_join r₁ r₂ hk1 hk2 hi hnt p.1.val p.2.val)
           · exact sameTrace_pure _ g _
     · exact sameTrace_pure _ g _
theorem sameTrace_forL {α β : Type} {π : Query→ Query} {g : World}
    {f₁ f₂ : α → CoreJob β} {xs : List α}
    (hf : ∀ a ∈ xs,SameTrace π g (f₁ a) (f₂ a)) :
    SameTrace π g (forL f₁ xs) (forL f₂ xs):=by
  induction xs with
  | nil=>exact sameTrace_pure π g []
  | cons a xs ih =>
    rw [forL,forL]
    refine sameTrace_bind (hf a List.mem_cons_self) ?_
    refine sameTrace_bind (ih fun x hx=>hf x (List.mem_cons_of_mem _ hx)) ?_
    exact sameTrace_pure π g _
theorem sameTrace_addM (r₁ r₂ : List Node) (g : World) {k i : Nat}
    (hk1 : 1 ≤ k) (hk2 : k ≤ 9) (hi : i < 4096) (hnt : isTopTip k i=false)
    (ps : List Pair) (m : List (Pair × Node)) :
    SameTrace (remapTop r₁ r₂) g
      (addM (treeCtx 3 0 r₁) k i ps m) (addM (treeCtx 3 0 r₂) k i ps m):=by
  induction ps generalizing m with
  | nil=>exact sameTrace_pure _ g m
  | cons p ps ih =>
    rw [addM,addM]
    split
    · exact ih m
    · refine sameTrace_bind
        (sameTrace_hash (remapTop_join r₁ r₂ hk1 hk2 hi hnt p.1 p.2)) ?_
      exact ih _
theorem sameTrace_batchM (r₁ r₂ : List Node) (g : World) :
  ∀ (t : Tr) (k i : Nat),TopShapeOk t k i→ ∀ (s : St),
   SameTrace (remapTop r₁ r₂) g
    (batchM (treeCtx 3 0 r₁) t k i s) (batchM (treeCtx 3 0 r₂) t k i s):=by
 intro t
 induction t with
 | tip r =>
  intro k i hok s
  obtain ⟨hr,htip⟩:=hok
  cases s with
  | join=>exact sameTrace_pure _ g _
  | tip seen =>
   rw [batchM,batchM]
   refine sameTrace_bind (sameTrace_forL fun n hn => ?_) (sameTrace_pure _ g _)
   have hlt : n < r:=List.mem_range.mp (List.mem_of_mem_drop hn)
   exact sameTrace_hash (remapTop_tip r₁ r₂ htip (by omega))
 | join b n tl tr ihl ihr =>
  intro k i hok s
  obtain ⟨hk1,hk2,hi,hnt,hl,hr⟩:=hok
  cases s with
  | tip=>exact sameTrace_pure _ g _
  | join seen l r _ _ _ =>
   rw [batchM,batchM]
   refine sameTrace_bind (ihl (k - 1) (2 * i) hl l) ?_
   refine sameTrace_bind (ihr (k - 1) (2 * i + 1) hr r) ?_
   refine sameTrace_bind (sameTrace_addM r₁ r₂ g hk1 hk2 hi hnt _ seen) ?_
   exact sameTrace_pure _ g _
theorem sameTrace_searchM (r₁ r₂ : List Node) (g : World) (t : Tr) (k : Nat)
  (hok : TopShapeOk t k 0) :
  SameTrace (remapTop r₁ r₂) g
   (searchM (treeCtx 3 0 r₁) t k) (searchM (treeCtx 3 0 r₂) t k):=by
 cases t with
 | tip=>exact sameTrace_pure _ g none
 | join b n tl tr =>
  obtain ⟨_,_,_,_,hl,hr⟩:=hok
  rw [searchM,searchM]
  refine sameTrace_bind
   (sameTrace_fillM b (sameTrace_nextM r₁ r₂ g tl (k - 1) 0 hl)
    (sameTrace_nextM r₁ r₂ g tr (k - 1) 1 hr) _ _) ?_
  rcases eval g (fillM b _ _ _ _) with ⟨_,h⟩
  dsimp only
  cases h.q with
  | cons=>exact sameTrace_pure _ g _
  | nil =>
   refine sameTrace_bind (sameTrace_batchM r₁ r₂ g tl (k - 1) 0 hl h.l) ?_
   refine sameTrace_bind (sameTrace_batchM r₁ r₂ g tr (k - 1) 1 hr h.r) ?_
   exact sameTrace_pure _ g _
theorem topMatch_remap_eq (r₁ r₂ : List Node) (g : World) :
  eval (liftInv (remapTop r₁ r₂) g) (topMatch r₁)=eval g (topMatch r₂) ∧
  blocks (play (liftInv (remapTop r₁ r₂) g) (topMatch r₁).run).1 =
   blocks (play g (topMatch r₂).run).1:=by
 unfold topMatch
 exact sameTrace_searchM r₁ r₂ g (htShape 3) (ht 3) htShape3_ok
theorem topMatch_mgfSum_eq_nil (z : Rat) (z₀ : World) (rows : List Node) :
  mgfSum z (topMatch rows).run (allTables z₀ privTop) =
   mgfSum z (topMatch []).run (allTables z₀ privTop):=by
 unfold mgfSum
 rw [← ratSum_liftInv_eq (remapTop_involutive rows []) (remapTop_mem_privTop rows [])
  (w:=fun g=>z ^ blocks (play g (topMatch rows).run).1)
  (fun g h eq=>by
   dsimp only
   have hb : blocks (play h (topMatch rows).run).1=blocks (play g (topMatch rows).run).1 :=
    topMatch_blocks_depends_only_on_privTop rows g h eq
   rw [hb]) z₀]
 apply ratSum_congr
 intro g _
 rw [(topMatch_remap_eq rows [] g).2]
end A156.TopSep
end
end

