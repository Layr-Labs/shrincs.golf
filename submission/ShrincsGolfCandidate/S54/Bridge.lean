-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Bgs4.Ext2899.DetachedGameR97
import ShrincsGolfCandidate.Bgs4.Ext2899.DetFMDigestElim
import ShrincsGolfCandidate.Bgs4.Ext2899.DetFMLazyEager
import ShrincsGolfCandidate.S54.Sampler
import ShrincsGolfCandidate.S2795.RedProjGen
import ShrincsGolfCandidate.Bgs4.Ext2899.EarlyChernoff2899

/-! Canonical public points of the private-step walk. The message hash
keeps its 97-bit field. Values from modulus through 2^91 - 1 are excluded. -/
namespace ShrincsGolfCandidate.S54

open ShrincsGolf
open S2795 (R_BITS RVal TAG_H_MSG)
open S2795.Wire (wireHMsg)
open S2795.Red (hMsgFrame hMsgFrame_wireHMsg wireHMsg_of_hMsgFrame)

def publicBits : ℕ := 91
theorem salt_fits (z : Salt) : z.val < 2 ^ publicBits :=
  (ZMod.val_lt z).trans_le (by decide)

def widen (r : Salt) : RVal := BitVec.ofNat R_BITS r.val

theorem widen_toNat (r : Salt) : (widen r).toNat = r.val :=
  Nat.mod_eq_of_lt ((salt_fits r).trans_le (by decide))

def narrow (x : RVal) : Option Salt :=
  if x.toNat < modulus then some (x.toNat : Salt) else none

theorem narrow_widen (r : Salt) : narrow (widen r) = some r := by
  rw [narrow, widen_toNat, if_pos (ZMod.val_lt r), ZMod.natCast_zmod_val]

theorem widen_of_narrow {x : RVal} {r : Salt} (h : narrow x = some r) : x = widen r := by
  unfold narrow at h
  split_ifs at h with hx
  obtain rfl := Option.some.inj h
  apply BitVec.eq_of_toNat_eq
  rw [widen_toNat, ZMod.val_natCast, Nat.mod_eq_of_lt hx]

/-- Salt and message of a message-hash query of the game. -/
noncomputable def hMsgFrameM (q : Query) : Option (Salt × Message) :=
  (hMsgFrame q).bind fun a => (narrow a.1).map fun r => (r, a.2)

theorem hMsgFrameM_wireHMsg (r : Salt) (m : Message) : hMsgFrameM (wireHMsg (widen r) m) = some (r, m) := by
  unfold hMsgFrameM; rw [hMsgFrame_wireHMsg]; simp only [Option.bind_some, narrow_widen, Option.map_some]

theorem wireHMsg_of_hMsgFrameM {q : Query} {r : Salt} {m : Message} (h : hMsgFrameM q = some (r, m)) : q = wireHMsg (widen r) m := by
  unfold hMsgFrameM at h
  rcases e : hMsgFrame q with _ | ⟨x, m'⟩
  · rw [e] at h; cases h
  rw [e] at h
  simp only [Option.bind_some] at h
  rcases n : narrow x with _ | r'
  · rw [n] at h; cases h
  rw [n] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  rw [wireHMsg_of_hMsgFrame e, widen_of_narrow n]

theorem hMsgFrame_of_hMsgFrameM {q : Query} {a : Salt × Message} (h : hMsgFrameM q = some a) : hMsgFrame q = some (widen a.1, a.2) := by
  rw [wireHMsg_of_hMsgFrameM (r := a.1) (m := a.2) h, hMsgFrame_wireHMsg]

theorem queryTag_of_hMsgFrameM {q : Query} {a : Salt × Message} (h : hMsgFrameM q = some a) : ShrincsGolfCandidate.S2795.Wire.queryTag q = TAG_H_MSG :=
  ShrincsGolfCandidate.S2795.Red.queryTag_of_hMsgFrame (hMsgFrame_of_hMsgFrameM h)

theorem line_injective (z : Seed) :
    Set.InjOn (lineG z) (Set.Iio (2^26 : ℕ)) := by
  intro i hi j hj he
  have hi' : i < modulus := lt_trans hi (by decide : 2^26 < modulus)
  have hj' : j < modulus := lt_trans hj (by decide : 2^26 < modulus)
  have hc : (i : Salt) = (j : Salt) :=
    mul_right_cancel₀ z.2.ne_zero (add_left_cancel he)
  have hv := congrArg ZMod.val hc
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at hv

end ShrincsGolfCandidate.S54

/-! DetachedGameR97 with an independent private seed type R. Only points in G
are observable. The adversary, state, logs and digest streams are unchanged. -/
namespace ShrincsGolfCandidate.S54

open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Adv Core St MState HqPre SgPre emptyCore initSt sampleList popOr signLookup earlyUpd freshUpd)

open OracleComp OracleSpec OracleComp.EvalDist
set_option maxRecDepth 8192

/-- Model parameters. -/
structure Prm (G D R : Type) where
  line : R → Nat → G
  T : Nat
  r0Dist : ProbComp R
  acc : ProbComp Bool
  dist : ProbComp D
  oth : ProbComp Bool

variable {G Msg D R : Type} [DecidableEq G] [DecidableEq Msg]

noncomputable def Prm.accProb (P : Prm G D R) : ENNReal := Pr[= true | P.acc]

/-- Sample the honest search prefix of `m` from `R₀`: walk the line, cache rejected points,
    stop at the first accepted point (returned, not cached: its status lives in `mst`). -/
def walk (P : Prm G D R) (m : Msg) (r0 : R) :
    Nat → Nat → (G × Msg → Option (Option D)) → ProbComp (Option G × (G × Msg → Option (Option D)))
  | 0, _, cache => pure (none, cache)
  | n + 1, i, cache =>
      match cache (P.line r0 i, m) with
      | some _ => walk P m r0 n (i + 1) cache
      | none => P.acc >>= fun b =>
          if b then pure (some (P.line r0 i), cache)
          else walk P m r0 n (i + 1) (Function.update cache (P.line r0 i, m) (some none))

/-- First touch of `m`: draw `R₀(m)` and sample its honest prefix. -/
def touch (P : Prm G D R) (m : Msg) (c : Core G Msg D) : ProbComp (Core G Msg D) :=
  match c.mst m with
  | .untouched => P.r0Dist >>= fun r0 => walk P m r0 P.T 0 c.cache >>= fun w =>
      pure { c with cache := w.2,
                    mst := Function.update c.mst m (match w.1 with | none => .noHon | some x => .hidden x) }
  | _ => pure c

def hqLookup (P : Prm G D R) (r : G) (m : Msg) (c : Core G Msg D) : ProbComp (HqPre G Msg D) :=
  match c.mst m with
  | .hidden x =>
      if r = x then pure (.early x c) else hqFresh
  | .earlyHit x g _ => if r = x then pure (.fin (some g) c) else hqFresh
  | .signedFresh x g => if r = x then pure (.fin (some g) c) else hqFresh
  | .signedEarly x g _ => if r = x then pure (.fin (some g) c) else hqFresh
  | _ => hqFresh
where
  hqFresh : ProbComp (HqPre G Msg D) :=
    match c.cache (r, m) with
    | some a => pure (.fin a c)
    | none => P.acc >>= fun b =>
        if b then P.dist >>= fun g =>
          pure (.fin (some g) { c with cache := Function.update c.cache (r, m) (some (some g)),
                                       tag3 := (r, m, g) :: c.tag3 })
        else pure (.fin none { c with cache := Function.update c.cache (r, m) (some none) })

def hqPre (P : Prm G D R) (r : G) (m : Msg) (c : Core G Msg D) : ProbComp (HqPre G Msg D) :=
  touch P m c >>= hqLookup P r m

/-- An `H_msg` query. Only the early-hit branch touches a stream (one early pop). -/
def hqStep (P : Prm G D R) (r : G) (m : Msg) (s : St G Msg D) : ProbComp (Option D × St G Msg D) :=
  hqPre P r m s.core >>= fun pre =>
    match pre with
    | .fin a c => pure (a, ⟨c, s.bRest, s.eRest⟩)
    | .early x c => popOr P.dist s.eRest >>= fun p =>
        pure (some p.1, ⟨earlyUpd m x p.1 c, s.bRest, p.2⟩)

def sgPre (P : Prm G D R) (m : Msg) (c : Core G Msg D) : ProbComp (SgPre G Msg D) :=
  touch P m c >>= fun c1 => pure (signLookup m c1)

/-- A signing query. Only the fresh branch touches a stream (one base pop). -/
def signStep (P : Prm G D R) (m : Msg) (s : St G Msg D) : ProbComp (Option (G × D) × St G Msg D) :=
  sgPre P m s.core >>= fun pre =>
    match pre with
    | .fin a c => pure (a, ⟨c, s.bRest, s.eRest⟩)
    | .fresh x c => popOr P.dist s.bRest >>= fun p =>
        pure (some (x, p.1), ⟨freshUpd m x p.1 c, p.2, s.eRest⟩)

/-- A non-`H_msg` query: raises `otherBad` with probability `Pr[= true | oth]`. -/
def otherStep (P : Prm G D R) (s : St G Msg D) : ProbComp (St G Msg D) :=
  P.oth >>= fun b => pure ⟨{ s.core with otherBad := s.core.otherBad || b }, s.bRest, s.eRest⟩

/-- Run an adversary with total budget `rem` (every query costs 1) and signing budget `srem`. -/
def run (P : Prm G D R) : Adv G Msg D → Nat → Nat → St G Msg D → ProbComp (St G Msg D)
  | .done, _, _, s => pure s
  | .hq r m k, rem, srem, s =>
      match rem with
      | 0 => pure s
      | rem' + 1 => hqStep P r m s >>= fun p => run P (k p.1) rem' srem p.2
  | .sign m k, rem, srem, s =>
      match rem, srem with
      | rem' + 1, srem' + 1 => signStep P m s >>= fun p => run P (k p.1) rem' srem' p.2
      | _, _ => pure s
  | .other k, rem, srem, s =>
      match rem with
      | 0 => pure s
      | rem' + 1 => otherStep P s >>= fun s' => run P k rem' srem s'

/-- The detached game: both streams empty, so every digest is a fresh `dist` draw. -/
def detGame (P : Prm G D R) (adv : Adv G Msg D) (Q L : Nat) : ProbComp (Core G Msg D) :=
  run P adv Q L (initSt [] []) >>= fun s => pure s.core

/-! ### 5. Basic structural lemmas -/

/-- `touch` changes only `cache` and `mst`. -/
theorem touch_support (P : Prm G D R) (m : Msg) (c : Core G Msg D) :
    ∀ c1 ∈ support (touch P m c),
      c1.sd = c.sd ∧ c1.basePops = c.basePops ∧ c1.tag3 = c.tag3 ∧ c1.early = c.early ∧
      c1.otherBad = c.otherBad ∧
      (∀ m', m' ≠ m → c1.mst m' = c.mst m') ∧
      (c.mst m ≠ .untouched → c1 = c) ∧
      (c.mst m = .untouched → c1.mst m = .noHon ∨ ∃ x, c1.mst m = .hidden x) := by
  intro c1 hc1
  unfold touch at hc1
  cases hm : c.mst m with
  | untouched =>
    rw [hm] at hc1
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hc1
    obtain ⟨r0, _, w, _, rfl⟩ := hc1
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · intro m' hne; simp [Function.update, hne]
    · intro h; exact absurd rfl h
    · intro _
      cases w.1 with
      | none => left; simp
      | some x => right; exact ⟨x, by simp⟩
  | noHon =>
    rw [hm] at hc1; simp only [support_pure, Set.mem_singleton_iff] at hc1; subst hc1
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun h => by cases h⟩
  | hidden x =>
    rw [hm] at hc1; simp only [support_pure, Set.mem_singleton_iff] at hc1; subst hc1
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun h => by cases h⟩
  | earlyHit x g k =>
    rw [hm] at hc1; simp only [support_pure, Set.mem_singleton_iff] at hc1; subst hc1
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun h => by cases h⟩
  | signedFresh x g =>
    rw [hm] at hc1; simp only [support_pure, Set.mem_singleton_iff] at hc1; subst hc1
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun h => by cases h⟩
  | signedEarly x g k =>
    rw [hm] at hc1; simp only [support_pure, Set.mem_singleton_iff] at hc1; subst hc1
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun h => by cases h⟩

end ShrincsGolfCandidate.S54

/-! Adapt DetFMDigestElim to Boolean answers and a private seed type.
As in Stride.count, leaves include still-open hits. -/
namespace ShrincsGolfCandidate.S54.DetFM
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Adv Core St MState HqPre SgPre emptyCore initSt sampleList popOr signLookup earlyUpd freshUpd)

open ShrincsGolfCandidate.Bgs4.Ext2899.AdaptivePoissonDom (GTree qb hitN)
set_option linter.unusedSectionVars false

variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]

/-! ### 1. The projection -/

/-- Sign the messages of `l` in order, then stop. -/
def signAll : List Msg → GTree Msg G Bool
  | [] => .leaf
  | m :: l => .sign m (fun _ => signAll l)

/-- **Digest elimination + projection.** The `GTree` that an R97 adversary becomes once the fresh
    digests are fixed to the stream `ρ` (consumed in order of first reveal). `mem` is the digest memory
    of the adversary's view; `all` lists every message (signed at every stop). -/
def toG (all : List Msg) : Adv G Msg D → Nat → Nat → (G × Msg → Option D) → List D →
    GTree Msg G Bool
  | .done, _, _, _, _ => signAll all
  | .hq r m k, rem, srem, mem, ρ =>
      match rem with
      | 0 => signAll all
      | rem' + 1 => .query m r (fun ω =>
          if ω then
            match mem (r, m) with
            | some g => toG all (k (some g)) rem' srem mem ρ
            | none =>
              match ρ with
              | g :: ρ' => toG all (k (some g)) rem' srem (Function.update mem (r, m) (some g)) ρ'
              | [] => signAll all
          else toG all (k none) rem' srem mem ρ)
  | .sign m k, rem, srem, mem, ρ =>
      match rem, srem with
      | rem' + 1, srem' + 1 => .sign m (fun o =>
          match o with
          | none => toG all (k none) rem' srem' mem ρ
          | some (x, _) =>
            match mem (x, m) with
            | some g => toG all (k (some (x, g))) rem' srem' mem ρ
            | none =>
              match ρ with
              | g :: ρ' =>
                  toG all (k (some (x, g))) rem' srem' (Function.update mem (x, m) (some g)) ρ'
              | [] => signAll all)
      | _, _ => signAll all
  | .other k, rem, srem, mem, ρ =>
      match rem with
      | 0 => signAll all
      | rem' + 1 => toG all k rem' srem mem ρ

theorem toG_hq (all : List Msg) (r : G) (m : Msg) (k : Option D → Adv G Msg D) (rem srem : Nat)
    (mem : G × Msg → Option D) (ρ : List D) :
    toG all (.hq r m k) (rem + 1) srem mem ρ = .query m r (fun ω =>
      if ω then
        match mem (r, m) with
        | some g => toG all (k (some g)) rem srem mem ρ
        | none =>
          match ρ with
          | g :: ρ' => toG all (k (some g)) rem srem (Function.update mem (r, m) (some g)) ρ'
          | [] => signAll all
      else toG all (k none) rem srem mem ρ) := by
  cases ρ <;> simp only [toG]

theorem toG_sign (all : List Msg) (m : Msg) (k : Option (G × D) → Adv G Msg D) (rem srem : Nat)
    (mem : G × Msg → Option D) (ρ : List D) :
    toG all (.sign m k) (rem + 1) (srem + 1) mem ρ = .sign m (fun o =>
      match o with
      | none => toG all (k none) rem srem mem ρ
      | some (x, _) =>
        match mem (x, m) with
        | some g => toG all (k (some (x, g))) rem srem mem ρ
        | none =>
          match ρ with
          | g :: ρ' => toG all (k (some (x, g))) rem srem (Function.update mem (x, m) (some g)) ρ'
          | [] => signAll all) := by
  simp only [toG]

theorem toG_other (all : List Msg) (k : Adv G Msg D) (rem srem : Nat) (mem : G × Msg → Option D)
    (ρ : List D) : toG all (.other k) (rem + 1) srem mem ρ = toG all k rem srem mem ρ := rfl

theorem toG_done (all : List Msg) (rem srem : Nat) (mem : G × Msg → Option D) (ρ : List D) :
    toG all (.done : Adv G Msg D) rem srem mem ρ = signAll all := rfl

theorem toG_hq_zero (all : List Msg) (r : G) (m : Msg) (k : Option D → Adv G Msg D) (srem : Nat)
    (mem : G × Msg → Option D) (ρ : List D) : toG all (.hq r m k) 0 srem mem ρ = signAll all := rfl

theorem toG_other_zero (all : List Msg) (k : Adv G Msg D) (srem : Nat) (mem : G × Msg → Option D)
    (ρ : List D) : toG all (.other k) 0 srem mem ρ = signAll all := rfl

theorem toG_sign_zero (all : List Msg) (m : Msg) (k : Option (G × D) → Adv G Msg D) (rem srem : Nat)
    (mem : G × Msg → Option D) (ρ : List D) (h : rem = 0 ∨ srem = 0) :
    toG all (.sign m k) rem srem mem ρ = signAll all := by
  rcases h with rfl | rfl
  · rfl
  · cases rem <;> rfl


variable {R : Type}

abbrev Sample (G R : Type) := (G → Bool) × R

def first (d : R → ℕ → G) (T : ℕ) (a : G → Bool) (z : R) :=
  ((List.range T).find? fun i => a (d z i)).map (d z)

def sigOut (d : R → ℕ → G) (T : ℕ) (s : Sample G R) :=
  (first d T s.1 s.2).map fun x => (x,s.1 x)

def hit (S : Finset G) : Option (G × Bool) → Bool
  | none => false
  | some (r,_) => decide (r ∈ S)

section Kc
variable [Fintype Msg]
/-- The honest (signer) point of message `m` in the eager sample `ξ`. -/
def honOf (d : R → ℕ → G) (T : ℕ) (ξ : Msg → Sample G R) (m : Msg) : Option G :=
  first d T (ξ m).1 (ξ m).2


def KC (d : R → ℕ → G) (T : ℕ) :
    GTree Msg G Bool → (Msg → Finset G) → Finset Msg → (Msg → Sample G R) → ℕ
  | .leaf, S, Dn, ξ => ∑ m, hitN hit S Dn m (sigOut d T (ξ m))
  | .query m x k, S, Dn, ξ =>
    KC d T (k ((ξ m).1 x)) (Function.update S m (insert x (S m))) Dn ξ
  | .sign m k, S, Dn, ξ =>
    hitN hit S Dn m (sigOut d T (ξ m)) + KC d T (k (sigOut d T (ξ m))) S (insert m Dn) ξ

theorem KC_query (d : R → ℕ → G) (T : ℕ) (m : Msg) (x : G) (k : Bool → GTree Msg G Bool)
    (S : Msg → Finset G) (Dn : Finset Msg) (ξ : Msg → Sample G R) :
    KC d T (.query m x k) S Dn ξ = KC d T (k ((ξ m).1 x)) (Function.update S m (insert x (S m))) Dn ξ :=
  rfl

theorem KC_sign (d : R → ℕ → G) (T : ℕ) (m : Msg) (k : Option (G × Bool) → GTree Msg G Bool)
    (S : Msg → Finset G) (Dn : Finset Msg) (ξ : Msg → Sample G R) :
    KC d T (.sign m k) S Dn ξ =
      hitN hit S Dn m (sigOut d T (ξ m)) +
        KC d T (k (sigOut d T (ξ m))) S (insert m Dn) ξ :=
  rfl

theorem sigOut_eq (d : R → ℕ → G) (T : ℕ) (ξ : Msg → Sample G R) (m : Msg) :
    sigOut d T (ξ m) = (honOf d T ξ m).map (fun r => (r, (ξ m).1 r)) := rfl

/-- "Hit": unsigned, and the honest point is already queried. -/
def hitS (d : R → ℕ → G) (T : ℕ) (ξ : Msg → Sample G R) (S : Msg → Finset G) (Dn : Finset Msg)
    (m : Msg) : Prop :=
  m ∉ Dn ∧ ∃ r, honOf d T ξ m = some r ∧ r ∈ S m

open Classical in
theorem hitN_eq (d : R → ℕ → G) (T : ℕ) (ξ : Msg → Sample G R) (S : Msg → Finset G) (Dn : Finset Msg)
    (m : Msg) :
    hitN hit S Dn m (sigOut d T (ξ m)) =
      if hitS d T ξ S Dn m then 1 else 0 := by
  rw [sigOut_eq]
  unfold hitN hitS
  by_cases hm : m ∈ Dn
  · simp [hm]
  · cases h : honOf d T ξ m with
    | none => simp [hm, hit]
    | some r => simp [hm, hit]

theorem hitN_congr (d : R → ℕ → G) (T : ℕ) (ξ : Msg → Sample G R) {S S' : Msg → Finset G}
    {Dn Dn' : Finset Msg} {m : Msg} (h : hitS d T ξ S Dn m ↔ hitS d T ξ S' Dn' m) :
    hitN hit S Dn m (sigOut d T (ξ m)) =
      hitN hit S' Dn' m (sigOut d T (ξ m)) := by
  classical
  rw [hitN_eq, hitN_eq]
  by_cases h1 : hitS d T ξ S Dn m
  · rw [if_pos h1, if_pos (h.mp h1)]
  · rw [if_neg h1, if_neg (fun h2 => h1 (h.mpr h2))]

theorem hitN_empty (d : R → ℕ → G) (T : ℕ) (ξ : Msg → Sample G R) (Dn : Finset Msg) (m : Msg) :
    hitN hit (fun _ => (∅ : Finset G)) Dn m (sigOut d T (ξ m)) = 0 := by
  classical
  rw [hitN_eq, if_neg]
  rintro ⟨_, r, _, hr⟩
  exact Finset.notMem_empty r hr

theorem hitS_query (d : R → ℕ → G) (T : ℕ) (ξ : Msg → Sample G R) (S : Msg → Finset G) (Dn : Finset Msg)
    (m : Msg) (x : G) (m' : Msg) :
    hitS d T ξ (Function.update S m (insert x (S m))) Dn m' ↔
      hitS d T ξ S Dn m' ∨ (m' = m ∧ m ∉ Dn ∧ honOf d T ξ m = some x) := by
  unfold hitS
  by_cases hm : m' = m
  · subst hm
    simp only [Function.update_self, Finset.mem_insert, true_and]
    constructor
    · rintro ⟨hD, r, hr, hrx | hrS⟩
      · subst hrx; exact Or.inr ⟨hD, hr⟩
      · exact Or.inl ⟨hD, r, hr, hrS⟩
    · rintro (⟨hD, r, hr, hrS⟩ | ⟨hD, hr⟩)
      · exact ⟨hD, r, hr, Or.inr hrS⟩
      · exact ⟨hD, x, hr, Or.inl rfl⟩
  · simp only [Function.update_of_ne hm, hm, false_and, or_false]

theorem hitS_insert (d : R → ℕ → G) (T : ℕ) (ξ : Msg → Sample G R) (S : Msg → Finset G) (Dn : Finset Msg)
    (m m' : Msg) : hitS d T ξ S (insert m Dn) m' ↔ m' ≠ m ∧ hitS d T ξ S Dn m' := by
  unfold hitS
  simp only [Finset.mem_insert, not_or]
  tauto

/-- **`Kc` depends on `(S, D)` only through the per-message dead/hit status.** -/
theorem Kc_congr (d : R → ℕ → G) (T : ℕ) (ξ : Msg → Sample G R) :
    ∀ (t : GTree Msg G Bool) (S S' : Msg → Finset G) (Dn Dn' : Finset Msg),
      (∀ m, (m ∈ Dn ∨ honOf d T ξ m = none) ↔ (m ∈ Dn' ∨ honOf d T ξ m = none)) →
      (∀ m, hitS d T ξ S Dn m ↔ hitS d T ξ S' Dn' m) →
      KC d T t S Dn ξ = KC d T t S' Dn' ξ := by
  intro t
  induction t with
  | leaf =>
            intro S S' Dn Dn' _ h
            exact Finset.sum_congr rfl fun m _ => hitN_congr d T ξ (h m)
  | query m x k ih =>
    intro S S' Dn Dn' h1 h2
    rw [KC_query, KC_query]
    apply ih _ _ _ _ _ h1
    intro m'
    rw [hitS_query, hitS_query]
    have hD : honOf d T ξ m = some x → (m ∉ Dn ↔ m ∉ Dn') := by
      intro hx
      have := h1 m
      rw [hx] at this
      simp only [reduceCtorEq, or_false] at this
      exact not_congr this
    constructor
    · rintro (h | ⟨rfl, hDn, hx⟩)
      · exact Or.inl ((h2 m').mp h)
      · exact Or.inr ⟨rfl, (hD hx).mp hDn, hx⟩
    · rintro (h | ⟨rfl, hDn, hx⟩)
      · exact Or.inl ((h2 m').mpr h)
      · exact Or.inr ⟨rfl, (hD hx).mpr hDn, hx⟩
  | sign m k ih =>
    intro S S' Dn Dn' h1 h2
    rw [KC_sign, KC_sign, hitN_congr d T ξ (h2 m)]
    congr 1
    apply ih _ _ _ _ _ _ _
    · intro m'
      simp only [Finset.mem_insert]
      have := h1 m'
      tauto
    · intro m'
      rw [hitS_insert, hitS_insert, h2 m']

/-- Every path of `t`, started with signed set `Dn`, signs every message before it stops. -/
def SA : GTree Msg G Bool → Finset Msg → Prop
  | .leaf, Dn => ∀ m, m ∈ Dn
  | .query _ _ k, Dn => ∀ ω, SA (k ω) Dn
  | .sign m k, Dn => ∀ o, SA (k o) (insert m Dn)

/-- **Hit lemma.** If every path signs every message, an unsigned message whose honest point is
    already queried contributes exactly one hit, and can be moved to the signed set. -/
theorem Kc_hit (d : R → ℕ → G) (T : ℕ) (ξ : Msg → Sample G R) (m : Msg) (x : G)
    (hx : honOf d T ξ m = some x) :
    ∀ (t : GTree Msg G Bool) (S S' : Msg → Finset G) (Dn : Finset Msg),
      SA t Dn → m ∉ Dn → x ∈ S m → (∀ m', m' ≠ m → S' m' = S m') →
      KC d T t S Dn ξ = 1 + KC d T t S' (insert m Dn) ξ := by
  intro t
  induction t with
  | leaf =>
    intro S S' Dn hSA hm _ _
    exact absurd (hSA m) hm
  | query m' y k ih =>
    intro S S' Dn hSA hm hxS hS'
    rw [KC_query, KC_query]
    apply ih _ _ _ _ (hSA _) hm
    · by_cases h : m = m'
      · subst h; rw [Function.update_self]; exact Finset.mem_insert_of_mem hxS
      · rw [Function.update_of_ne h]; exact hxS
    · intro m'' hm''
      by_cases h : m'' = m'
      · subst h; rw [Function.update_self, Function.update_self, hS' m'' hm'']
      · rw [Function.update_of_ne h, Function.update_of_ne h, hS' m'' hm'']
  | sign m' k ih =>
    intro S S' Dn hSA hm hxS hS'
    classical
    rw [KC_sign, KC_sign]
    by_cases h : m' = m
    · subst h
      rw [hitN_eq, hitN_eq, if_pos ⟨hm, x, hx, hxS⟩, if_neg (fun h' => h'.1 (Finset.mem_insert_self _ _)),
        Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
      have hc := Kc_congr d T ξ (k (sigOut d T (ξ m'))) S S' (insert m' Dn) (insert m' Dn)
        (fun _ => Iff.rfl) (by
          intro m''
          rw [hitS_insert, hitS_insert]
          constructor
          · rintro ⟨hne, hh⟩; refine ⟨hne, ?_⟩; unfold hitS at hh ⊢; rw [hS' m'' hne]; exact hh
          · rintro ⟨hne, hh⟩; refine ⟨hne, ?_⟩; unfold hitS at hh ⊢; rw [← hS' m'' hne]; exact hh)
      rw [hc]; ring
    · have hN : hitN hit S Dn m' (sigOut d T (ξ m')) =
          hitN hit S' (insert m Dn) m' (sigOut d T (ξ m')) := by
        apply hitN_congr
        rw [hitS_insert]
        unfold hitS
        rw [hS' m' h]
        tauto
      rw [hN, ih _ _ _ _ (hSA _) (by simp only [Finset.mem_insert, not_or]; exact ⟨Ne.symm h, hm⟩) hxS hS',
        Finset.insert_comm]
      ring

/-- Signing everything with nothing queried produces no hit. -/
theorem Kc_signAll_empty (d : R → ℕ → G) (T : ℕ) (ξ : Msg → Sample G R) :
    ∀ (l : List Msg) (Dn : Finset Msg), KC d T (signAll l) (fun _ => ∅) Dn ξ = 0 := by
  intro l
  induction l with
  | nil => intro Dn; simp [signAll, KC, hitN_empty]
  | cons m l ih =>
    intro Dn
    show KC d T (.sign m (fun _ => signAll l)) (fun _ => ∅) Dn ξ = 0
    rw [KC_sign, hitN_empty, ih]

theorem SA_signAll : ∀ (l : List Msg) (Dn : Finset Msg), (∀ m, m ∈ Dn ∨ m ∈ l) →
    SA (G := G) (signAll l) Dn := by
  intro l
  induction l with
  | nil => intro Dn h m; simpa using h m
  | cons m l ih =>
    intro Dn h o
    apply ih
    intro m'
    rcases h m' with h1 | h1
    · exact Or.inl (Finset.mem_insert_of_mem h1)
    · rcases List.mem_cons.mp h1 with rfl | h1
      · exact Or.inl (Finset.mem_insert_self _ _)
      · exact Or.inr h1

theorem SA_toG (all : List Msg) (hall : ∀ m, m ∈ all) :
    ∀ (adv : Adv G Msg D) (rem srem : Nat) (mem : G × Msg → Option D) (ρ : List D) (Dn : Finset Msg),
      SA (toG all adv rem srem mem ρ) Dn := by
  have hsa : ∀ Dn, SA (G := G) (signAll all) Dn := fun Dn => SA_signAll all Dn (fun m => Or.inr (hall m))
  intro adv
  induction adv with
  | done => intro _ _ _ _ Dn; exact hsa Dn
  | hq r m k ih =>
    intro rem srem mem ρ Dn
    cases rem with
    | zero => exact hsa Dn
    | succ rem =>
      rw [toG_hq]
      intro ω
      dsimp only
      split
      · split
        · exact ih _ _ _ _ _ _
        · split
          · exact ih _ _ _ _ _ _
          · exact hsa Dn
      · exact ih _ _ _ _ _ _
  | sign m k ih =>
    intro rem srem mem ρ Dn
    cases rem with
    | zero => exact hsa Dn
    | succ rem =>
      cases srem with
      | zero => exact hsa Dn
      | succ srem =>
        rw [toG_sign]
        intro o
        dsimp only
        split
        · exact ih _ _ _ _ _ _
        · split
          · exact ih _ _ _ _ _ _
          · split
            · exact ih _ _ _ _ _ _
            · exact hsa _
  | other k ih =>
    intro rem srem mem ρ Dn
    cases rem with
    | zero => exact hsa Dn
    | succ rem => exact ih _ _ _ _ _

/-! ### 4. One projected step, read on an eager sample -/

/-- Inserting a queried point that is not the honest point (or of a closed message) is invisible. -/
theorem KC_ins_irrel (d : R → ℕ → G) (T : ℕ) (ξ : Msg → Sample G R) (t : GTree Msg G Bool)
    (S : Msg → Finset G) (Dn : Finset Msg) (m : Msg) (r : G)
    (h : honOf d T ξ m ≠ some r ∨ m ∈ Dn) :
    KC d T t (Function.update S m (insert r (S m))) Dn ξ = KC d T t S Dn ξ := by
  apply Kc_congr d T ξ t _ _ _ _ (fun _ => Iff.rfl)
  intro m'
  rw [hitS_query]
  constructor
  · rintro (h1 | ⟨rfl, hD, hx⟩)
    · exact h1
    · rcases h with h | h
      · exact absurd hx h
      · exact absurd h hD
  · exact Or.inl

/-- Closing a message without an honest point is invisible. -/
theorem KC_ins_dead (d : R → ℕ → G) (T : ℕ) (ξ : Msg → Sample G R) (t : GTree Msg G Bool)
    (S : Msg → Finset G) (Dn : Finset Msg) (m : Msg) (h : honOf d T ξ m = none) :
    KC d T t S (insert m Dn) ξ = KC d T t S Dn ξ := by
  apply Kc_congr d T ξ t _ _ _ _
  · intro m'
    simp only [Finset.mem_insert]
    by_cases hm : m' = m
    · subst hm; simp [h]
    · simp [hm]
  · intro m'
    rw [hitS_insert]
    constructor
    · exact fun h' => h'.2
    · intro h'
      refine ⟨?_, h'⟩
      rintro rfl
      obtain ⟨_, r, hr, _⟩ := h'
      rw [h] at hr; cases hr

theorem KC_toG_hq_mem (d : R → ℕ → G) (T : ℕ) (all : List Msg) (r : G) (m : Msg) (k : Option D → Adv G Msg D)
    (rem srem : Nat) (mem : G × Msg → Option D) (ρ : List D) (S : Msg → Finset G) (Dn : Finset Msg)
    (ξ : Msg → Sample G R) (g : D) (hω : (ξ m).1 r = true) (hmem : mem (r, m) = some g) :
    KC d T (toG all (.hq r m k) (rem + 1) srem mem ρ) S Dn ξ =
      KC d T (toG all (k (some g)) rem srem mem ρ) (Function.update S m (insert r (S m))) Dn ξ := by
  rw [toG_hq, KC_query]
  simp only [hω, hmem, ↓reduceIte]

theorem KC_toG_hq_pop (d : R → ℕ → G) (T : ℕ) (all : List Msg) (r : G) (m : Msg) (k : Option D → Adv G Msg D)
    (rem srem : Nat) (mem : G × Msg → Option D) (g : D) (ρ : List D) (S : Msg → Finset G)
    (Dn : Finset Msg) (ξ : Msg → Sample G R) (hω : (ξ m).1 r = true) (hmem : mem (r, m) = none) :
    KC d T (toG all (.hq r m k) (rem + 1) srem mem (g :: ρ)) S Dn ξ =
      KC d T (toG all (k (some g)) rem srem (Function.update mem (r, m) (some g)) ρ)
        (Function.update S m (insert r (S m))) Dn ξ := by
  rw [toG_hq, KC_query]
  simp only [hω, hmem, ↓reduceIte]

theorem KC_toG_hq_rej (d : R → ℕ → G) (T : ℕ) (all : List Msg) (r : G) (m : Msg) (k : Option D → Adv G Msg D)
    (rem srem : Nat) (mem : G × Msg → Option D) (ρ : List D) (S : Msg → Finset G) (Dn : Finset Msg)
    (ξ : Msg → Sample G R) (hω : (ξ m).1 r = false) :
    KC d T (toG all (.hq r m k) (rem + 1) srem mem ρ) S Dn ξ =
      KC d T (toG all (k none) rem srem mem ρ) (Function.update S m (insert r (S m))) Dn ξ := by
  rw [toG_hq, KC_query]
  simp only [hω, Bool.false_eq_true, ↓reduceIte]

theorem KC_toG_sign_none (d : R → ℕ → G) (T : ℕ) (all : List Msg) (m : Msg) (k : Option (G × D) → Adv G Msg D)
    (rem srem : Nat) (mem : G × Msg → Option D) (ρ : List D) (Dn : Finset Msg)
    (ξ : Msg → Sample G R) (hx : honOf d T ξ m = none) :
    KC d T (toG all (.sign m k) (rem + 1) (srem + 1) mem ρ) (fun _ => ∅) Dn ξ =
      KC d T (toG all (k none) rem srem mem ρ) (fun _ => ∅) (insert m Dn) ξ := by
  rw [toG_sign, KC_sign, hitN_empty, zero_add, sigOut_eq, hx]
  rfl

theorem KC_toG_sign_mem (d : R → ℕ → G) (T : ℕ) (all : List Msg) (m : Msg) (k : Option (G × D) → Adv G Msg D)
    (rem srem : Nat) (mem : G × Msg → Option D) (ρ : List D) (Dn : Finset Msg)
    (ξ : Msg → Sample G R) (x : G) (g : D) (hx : honOf d T ξ m = some x) (hmem : mem (x, m) = some g) :
    KC d T (toG all (.sign m k) (rem + 1) (srem + 1) mem ρ) (fun _ => ∅) Dn ξ =
      KC d T (toG all (k (some (x, g))) rem srem mem ρ) (fun _ => ∅) (insert m Dn) ξ := by
  rw [toG_sign, KC_sign, hitN_empty, zero_add, sigOut_eq, hx]
  simp only [Option.map_some, hmem]

theorem KC_toG_sign_pop (d : R → ℕ → G) (T : ℕ) (all : List Msg) (m : Msg) (k : Option (G × D) → Adv G Msg D)
    (rem srem : Nat) (mem : G × Msg → Option D) (g : D) (ρ : List D) (Dn : Finset Msg)
    (ξ : Msg → Sample G R) (x : G) (hx : honOf d T ξ m = some x) (hmem : mem (x, m) = none) :
    KC d T (toG all (.sign m k) (rem + 1) (srem + 1) mem (g :: ρ)) (fun _ => ∅) Dn ξ =
      KC d T (toG all (k (some (x, g))) rem srem (Function.update mem (x, m) (some g)) ρ) (fun _ => ∅)
        (insert m Dn) ξ := by
  rw [toG_sign, KC_sign, hitN_empty, zero_add, sigOut_eq, hx]
  simp only [Option.map_some, hmem]

end Kc

section Qb

variable [Fintype G]

theorem qb_signAll : ∀ l : List Msg, qb (signAll (G := G) l) = 0 := by
  intro l
  induction l with
  | nil => rfl
  | cons m l ih =>
    show (Finset.univ.sup fun _ => qb (signAll (G := G) l)) = 0
    rw [ih]
    exact Nat.le_zero.mp (Finset.sup_le fun _ _ => le_rfl)

/-- The projected tree makes at most `rem` `H_msg` queries on every path. -/
theorem qb_toG (all : List Msg) :
    ∀ (adv : Adv G Msg D) (rem srem : Nat) (mem : G × Msg → Option D) (ρ : List D),
      qb (toG all adv rem srem mem ρ) ≤ rem := by
  intro adv
  induction adv with
  | done => intro rem _ _ _; rw [toG, qb_signAll]; exact Nat.zero_le _
  | hq r m k ih =>
    intro rem srem mem ρ
    cases rem with
    | zero => show qb (signAll (G := G) all) ≤ 0; rw [qb_signAll]
    | succ rem =>
      rw [toG_hq]
      simp only [qb]
      rw [Nat.add_comm]
      apply Nat.add_le_add_right
      apply Finset.sup_le
      intro ω _
      split
      · split
        · exact ih _ _ _ _ _
        · split
          · exact ih _ _ _ _ _
          · rw [qb_signAll]; exact Nat.zero_le _
      · exact ih _ _ _ _ _
  | sign m k ih =>
    intro rem srem mem ρ
    cases rem with
    | zero => show qb (signAll (G := G) all) ≤ 0; rw [qb_signAll]
    | succ rem =>
      cases srem with
      | zero => show qb (signAll (G := G) all) ≤ rem + 1; rw [qb_signAll]; exact Nat.zero_le _
      | succ srem =>
        rw [toG_sign]
        simp only [qb]
        apply Finset.sup_le
        intro o _
        refine le_trans ?_ (Nat.le_succ rem)
        split
        · exact ih _ _ _ _ _
        · split
          · exact ih _ _ _ _ _
          · split
            · exact ih _ _ _ _ _
            · rw [qb_signAll]; exact Nat.zero_le _
  | other k ih =>
    intro rem srem mem ρ
    cases rem with
    | zero => show qb (signAll (G := G) all) ≤ 0; rw [qb_signAll]
    | succ rem => exact le_trans (ih _ _ _ _) (Nat.le_succ rem)

end Qb

end ShrincsGolfCandidate.S54.DetFM

/-! Deferred decisions for an arbitrary seed distribution. The ghost map
records a complete private seed after first touch. Before first touch its
conditional weight is the actual probability mass of that seed. -/
namespace ShrincsGolfCandidate.S54.DetFM

open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ev_const ev_const_mul Adv Core St MState HqPre SgPre emptyCore initSt sampleList popOr signLookup earlyUpd freshUpd)

open ShrincsGolfCandidate.Bgs4.Ext2899.R97.DetFM
  (ev_bool ev_sum ev_sampleList_succ prod_split_at prod_congr_at
   memOf doneSet touchCore touchCore_hon touchCore_isU touchCore_isDone touchCore_dig
   mst_eq_untouched memOf_fresh mem_doneSet doneSet_mst memOf_honUpd freshT freshF memOf_cache
   SameView memOf_of_view doneSet_of_view)
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]
variable {R : Type} [DecidableEq R] [Fintype R]

theorem accProb_le_one {G : Type} (P : Prm G D R) : P.accProb ≤ 1 := probOutput_le_one

/-! ### 1. The conditional weight -/

/-- One `H_msg` answer under the honest law: accepted with probability `p` (Boolean table). -/
noncomputable def wNu (p : ℝ≥0∞) (ω : Bool) : ℝ≥0∞ := if ω = true then p else 1 - p

/-- A known acceptance bit. -/
noncomputable def wInd (b : Bool) (ω : Bool) : ℝ≥0∞ := if ω = b then 1 else 0

theorem wNu_split (p : ℝ≥0∞) (ω : Bool) : wNu p ω = p * wInd true ω + (1 - p) * wInd false ω := by
  cases ω <;> simp [wNu, wInd]

/-- Conditional weight of the answer at point `y` of message `m`: known from the cache, known
    accepted at the honest point `h`, fresh (`ν`) otherwise. -/
noncomputable def wCell (p : ℝ≥0∞) (cache : G × Msg → Option (Option D)) (h : Option G) (m : Msg)
    (y : G) (ω : Bool) : ℝ≥0∞ :=
  match cache (y, m) with
  | some v => wInd v.isSome ω
  | none => if h = some y then wInd true ω else wNu p ω

theorem sum_wNu (p : ℝ≥0∞) (hp : p ≤ 1) : ∑ ω : Bool, wNu p ω = 1 := by
  rw [Fintype.sum_bool]
  simp [wNu, add_tsub_cancel_of_le hp]

theorem sum_wInd (b : Bool) : ∑ ω : Bool, wInd b ω = 1 := by
  rw [Fintype.sum_bool]
  cases b <;> simp [wInd]

theorem sum_wCell (p : ℝ≥0∞) (hp : p ≤ 1) (cache : G × Msg → Option (Option D)) (h : Option G)
    (m : Msg) (y : G) : ∑ ω, wCell p cache h m y ω = 1 := by
  unfold wCell
  cases cache (y, m) with
  | some v => exact sum_wInd _
  | none =>
    by_cases hy : h = some y
    · simp only [hy, ↓reduceIte]; exact sum_wInd _
    · simp only [hy, ↓reduceIte]; exact sum_wNu p hp

theorem wCell_update_ne (p : ℝ≥0∞) (cache : G × Msg → Option (Option D)) (h : Option G) (m : Msg)
    (y : G) (ω : Bool) (z : G × Msg) (v : Option (Option D)) (hz : (y, m) ≠ z) :
    wCell p (Function.update cache z v) h m y ω = wCell p cache h m y ω := by
  unfold wCell; rw [Function.update_of_ne hz]

section Weights

variable [Fintype G]

/-- Conditional weight of message `m`'s sample: the prior if untouched; otherwise the ghost start
    `g m` and the per-point cells. -/
noncomputable def wMsg (P : Prm G D R) (c : Core G Msg D) (g : Msg → R) (m : Msg) (s : Sample G R) :
    ℝ≥0∞ :=
  if (c.mst m).isU = true then Pr[= s.2 | P.r0Dist] * ∏ y, wNu P.accProb (s.1 y)
  else (if s.2 = g m then 1 else 0) * ∏ y, wCell P.accProb c.cache (c.mst m).hon m y (s.1 y)

theorem wMsg_congr2 (P : Prm G D R) (c c' : Core G Msg D) (g g' : Msg → R) (m : Msg) (s : Sample G R)
    (hU : (c'.mst m).isU = (c.mst m).isU) (hhon : (c'.mst m).hon = (c.mst m).hon)
    (hcache : ∀ y, c'.cache (y, m) = c.cache (y, m)) (hg : g' m = g m) :
    wMsg P c' g' m s = wMsg P c g m s := by
  unfold wMsg wCell
  simp only [hU, hhon, hcache, hg]

theorem wMsg_congr (P : Prm G D R) (c c' : Core G Msg D) (g g' : Msg → R) (m : Msg) (s : Sample G R)
    (hmst : c'.mst m = c.mst m) (hcache : ∀ y, c'.cache (y, m) = c.cache (y, m)) (hg : g' m = g m) :
    wMsg P c' g' m s = wMsg P c g m s :=
  wMsg_congr2 P c c' g g' m s (by rw [hmst]) (by rw [hmst]) hcache hg

theorem sum_wMsg (P : Prm G D R) (hp : P.accProb ≤ 1) (c : Core G Msg D) (g : Msg → R) (m : Msg) :
    ∑ s : Sample G R, wMsg P c g m s = 1 := by
  rw [Fintype.sum_prod_type]
  unfold wMsg
  by_cases hU : (c.mst m).isU = true
  · simp only [hU, ↓reduceIte, ← Finset.sum_mul]
    have hmass : ∑ r, Pr[= r | P.r0Dist] = 1 := by
      have h := tsum_probOutput_eq_sub P.r0Dist
      rw [tsum_fintype] at h
      simp_all
    simp_rw [hmass, one_mul]
    have h := Fintype.prod_sum (fun (_ : G) (ω : Bool) => wNu P.accProb ω)
    rw [← h]
    simp only [Finset.prod_const_one, sum_wNu P.accProb hp]
  · simp only [hU, Bool.false_eq_true, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ]
    have h := Fintype.prod_sum (fun (y : G) (ω : Bool) => wCell P.accProb c.cache (c.mst m).hon m y ω)
    rw [← h]
    simp only [Finset.prod_const_one, sum_wCell P.accProb hp]

variable [Fintype Msg]

/-- The conditional law of the eager sample given the lazy core `c` and the ghost starts `g`. -/
noncomputable def wAll (P : Prm G D R) (c : Core G Msg D) (g : Msg → R) (ξ : Msg → Sample G R) : ℝ≥0∞ :=
  ∏ m, wMsg P c g m (ξ m)

theorem sum_wAll (P : Prm G D R) (hp : P.accProb ≤ 1) (c : Core G Msg D) (g : Msg → R) :
    ∑ ξ, wAll P c g ξ = 1 := by
  unfold wAll
  have h := Fintype.prod_sum (fun (m : Msg) (s : Sample G R) => wMsg P c g m s)
  rw [← h]
  simp [sum_wMsg P hp]

end Weights
/-- One walk step: the fresh point `y` is accepted (it becomes the honest point) or rejected (cached). -/
theorem cells_walk_split [Fintype G] (p : ℝ≥0∞) (cache : G × Msg → Option (Option D)) (m : Msg) (y : G)
    (hc : cache (y, m) = none) (a : G → Bool) :
    ∏ y', wCell p cache none m y' (a y') =
      p * ∏ y', wCell p cache (some y) m y' (a y') +
        (1 - p) * ∏ y', wCell p (Function.update cache (y, m) (some none)) none m y' (a y') := by
  apply prod_split_at y
  · intro y' hy'
    constructor
    · unfold wCell
      cases cache (y', m) with
      | some v => rfl
      | none =>
        have : ¬ (some y = some y') := fun h => hy' (Option.some.inj h).symm
        simp [this]
    · exact wCell_update_ne _ _ _ _ _ _ _ _ (by intro h; exact hy' (Prod.mk.inj h).1)
  · unfold wCell
    rw [hc, Function.update_self]
    simp only [reduceCtorEq, ↓reduceIte, Option.isSome_none]
    exact wNu_split p (a y)

/-- **Walk martingale.** Sampling the honest prefix lazily preserves the conditional weight. -/
theorem walk_ev [Fintype G] (P : Prm G D R) (m : Msg) (r0 : R) (a : G → Bool) :
    ∀ (n i : ℕ) (cache : G × Msg → Option (Option D)),
      expectedValue (walk P m r0 n i cache) (fun w => ∏ y, wCell P.accProb w.2 w.1 m y (a y)) =
        ∏ y, wCell P.accProb cache none m y (a y) := by
  intro n
  induction n with
  | zero => intro i cache; simp [walk]
  | succ n ih =>
    intro i cache
    simp only [walk]
    split
    · exact ih _ _
    · rename_i hc
      rw [expectedValue_bind, ev_bool]
      simp only [↓reduceIte, expectedValue_pure, Bool.false_eq_true]
      rw [ih, cells_walk_split P.accProb cache m (P.line r0 i) hc a]
      rfl

/-- Facts about the support of the walk. -/
theorem walk_support (P : Prm G D R) (m : Msg) (r0 : R) :
    ∀ (n i : ℕ) (cache : G × Msg → Option (Option D)),
      (∀ y v, cache (y, m) = some v → v = none) →
      ∀ w ∈ support (walk P m r0 n i cache),
        (∀ z : G × Msg, z.2 ≠ m → w.2 z = cache z) ∧
        (∀ z v, cache z = some v → w.2 z = some v) ∧
        (∀ y v, w.2 (y, m) = some v → v = none) ∧
        (∀ x, w.1 = some x → w.2 (x, m) = none) ∧
        (∀ a : G → Bool, (∀ y, w.2 (y, m) = some none → a y = false) → (∀ x, w.1 = some x → a x = true) →
          ((List.range' i n).find? (fun j => a (P.line r0 j))).map (P.line r0) = w.1) := by
  intro n
  induction n with
  | zero =>
    intro i cache hpre w hw
    simp only [walk, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    refine ⟨fun _ _ => rfl, fun _ _ h => h, hpre, (fun _ h => by simp at h), (fun a _ _ => ?_)⟩
    simp
  | succ n ih =>
    intro i cache hpre w hw
    simp only [walk] at hw
    split at hw
    · rename_i v hv
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih (i + 1) cache hpre w hw
      refine ⟨h1, h2, h3, h4, fun a ha hx => ?_⟩
      have hv' : v = none := hpre _ _ hv
      subst hv'
      have hai : a (P.line r0 i) = false := ha _ (h2 _ _ hv)
      rw [List.range'_succ, List.find?_cons, hai]
      exact h5 a ha hx
    · rename_i hc
      rw [mem_support_bind_iff] at hw
      obtain ⟨b, -, hw⟩ := hw
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hw
        have hpre' : ∀ y v, Function.update cache (P.line r0 i, m) (some none) (y, m) = some v → v = none := by
          intro y v hv
          by_cases hy : (y, m) = (P.line r0 i, m)
          · rw [hy, Function.update_self] at hv; cases hv; rfl
          · rw [Function.update_of_ne hy] at hv; exact hpre y v hv
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih (i + 1) _ hpre' w hw
        refine ⟨?_, ?_, h3, h4, ?_⟩
        · intro z hz
          rw [h1 z hz, Function.update_of_ne]
          intro hzeq; apply hz; rw [hzeq]
        · intro z v hv
          apply h2
          rw [Function.update_of_ne]
          · exact hv
          · intro hzeq; rw [hzeq, hc] at hv; cases hv
        · intro a ha hx
          have hai : a (P.line r0 i) = false := ha _ (h2 _ _ (Function.update_self _ _ _))
          rw [List.range'_succ, List.find?_cons, hai]
          exact h5 a ha hx
      | true =>
        simp only [↓reduceIte, support_pure, Set.mem_singleton_iff] at hw
        subst hw
        refine ⟨fun _ _ => rfl, fun _ _ h => h, hpre, ?_, ?_⟩
        · intro x hx; cases hx; exact hc
        · intro a _ hx
          have hai : a (P.line r0 i) = true := hx _ rfl
          rw [List.range'_succ, List.find?_cons, hai]
          rfl

/-! ### 3. The lazy invariant (with ghost starts) -/

section Inv


/-- `a` agrees with what the lazy core knows about message `m`. -/
def Agree (c : Core G Msg D) (m : Msg) (a : G → Bool) : Prop :=
  (∀ y v, c.cache (y, m) = some v → a y = v.isSome) ∧
  (∀ x, (c.mst m).hon = some x → a x = true)

/-- The lazy invariant. `g m` is the ghost start `R₀(m)` of a touched message. -/
structure LzInv (d : R → ℕ → G) (T : ℕ) (c : Core G Msg D) (g : Msg → R) : Prop where
  ucache : ∀ m, (c.mst m).isU = true → ∀ y, c.cache (y, m) = none
  honc : ∀ m x, (c.mst m).hon = some x → c.cache (x, m) = none
  cons : ∀ m, (c.mst m).isU = false → ∀ a : G → Bool, Agree c m a → first d T a (g m) = (c.mst m).hon

theorem lzInv_empty (d : R → ℕ → G) (T : ℕ) (g : Msg → R) : LzInv d T (emptyCore : Core G Msg D) g :=
  ⟨fun _ _ _ => rfl, fun _ _ h => by simp [emptyCore, MState.hon] at h,
    fun _ h => by simp [emptyCore, MState.isU] at h⟩

theorem fA_eq_find (P : Prm G D R) (d : R → ℕ → G) (hline : P.line = d) (a : G → Bool)
    (r0 : R) :
    first d P.T a r0 = ((List.range' 0 P.T).find? (fun j => a (P.line r0 j))).map (P.line r0) := by
  subst d
  rw [first, List.range_eq_range']

variable [Fintype G] [Fintype Msg]

theorem supp_of_ne (P : Prm G D R) (c : Core G Msg D) (g : Msg → R) (ξ : Msg → Sample G R)
    (hhon : ∀ m x, (c.mst m).hon = some x → c.cache (x, m) = none) (hW : wAll P c g ξ ≠ 0) :
    ∀ m, (c.mst m).isU = false → (ξ m).2 = g m ∧ Agree c m (ξ m).1 := by
  intro m hT
  have hm : wMsg P c g m (ξ m) ≠ 0 := by
    intro h0; apply hW; unfold wAll; exact Finset.prod_eq_zero (Finset.mem_univ m) h0
  unfold wMsg at hm
  rw [hT] at hm
  simp only [Bool.false_eq_true, ↓reduceIte] at hm
  have h1 := left_ne_zero_of_mul hm
  have h2 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hm)
  refine ⟨by by_contra h; simp [h] at h1, ?_, ?_⟩
  · intro y v hv
    have := h2 y (Finset.mem_univ y)
    unfold wCell wInd at this; rw [hv] at this
    by_contra h; simp [h] at this
  · intro x hx
    have := h2 x (Finset.mem_univ x)
    unfold wCell at this; rw [hhon m x hx] at this
    simp only [hx, ↓reduceIte] at this
    unfold wInd at this
    by_contra h; simp [h] at this

theorem hon_of_supp (P : Prm G D R) (d : R → ℕ → G) (T : ℕ) (c : Core G Msg D) (g : Msg → R)
    (ξ : Msg → Sample G R) (hI : LzInv d T c g) (hW : wAll P c g ξ ≠ 0) (m : Msg)
    (hT : (c.mst m).isU = false) : honOf d T ξ m = (c.mst m).hon := by
  obtain ⟨h2, hA⟩ := supp_of_ne P c g ξ hI.honc hW m hT
  unfold honOf; rw [h2]; exact hI.cons m hT _ hA

theorem acc_of_supp (P : Prm G D R) (d : R → ℕ → G) (T : ℕ) (c : Core G Msg D) (g : Msg → R)
    (ξ : Msg → Sample G R) (hI : LzInv d T c g) (hW : wAll P c g ξ ≠ 0) (m : Msg)
    (hT : (c.mst m).isU = false) :
    (∀ y v, c.cache (y, m) = some v → (ξ m).1 y = v.isSome) ∧
    (∀ x, (c.mst m).hon = some x → (ξ m).1 x = true) :=
  (supp_of_ne P c g ξ hI.honc hW m hT).2

end Inv

/-! ### 4. The first touch -/

theorem touch_untouched (P : Prm G D R) (m : Msg) (c : Core G Msg D) (hU : (c.mst m).isU = true) :
    touch P m c = P.r0Dist >>= fun r0 => walk P m r0 P.T 0 c.cache >>= fun w => pure (touchCore c m w) := by
  unfold touch
  rw [mst_eq_untouched hU]
  rfl

theorem touch_touched (P : Prm G D R) (m : Msg) (c : Core G Msg D) (hU : (c.mst m).isU = false) :
    touch P m c = pure c := by
  unfold touch
  cases h : c.mst m <;> simp_all [MState.isU]

section TouchInv


theorem touch_inv (P : Prm G D R) (d : R → ℕ → G) (hline : P.line = d) (m : Msg)
    (c : Core G Msg D) (g : Msg → R) (hI : LzInv d P.T c g) (hU : (c.mst m).isU = true) (r0 : R)
    (w : Option G × (G × Msg → Option (Option D))) (hw : w ∈ support (walk P m r0 P.T 0 c.cache)) :
    LzInv d P.T (touchCore c m w) (Function.update g m r0) := by
  obtain ⟨h1, _, h3, h4, h5⟩ := walk_support P m r0 P.T 0 c.cache
    (by intro y v hv; rw [hI.ucache m hU y] at hv; cases hv) w hw
  refine ⟨?_, ?_, ?_⟩
  · intro m' hU' y
    by_cases hm : m' = m
    · subst hm; rw [touchCore_isU] at hU'; cases hU'
    · have hmst : (touchCore c m w).mst m' = c.mst m' := Function.update_of_ne hm _ _
      rw [hmst] at hU'
      show w.2 (y, m') = none
      rw [h1 (y, m') hm]; exact hI.ucache m' hU' y
  · intro m' x hx
    by_cases hm : m' = m
    · subst hm; rw [touchCore_hon] at hx; exact h4 x hx
    · have hmst : (touchCore c m w).mst m' = c.mst m' := Function.update_of_ne hm _ _
      rw [hmst] at hx
      show w.2 (x, m') = none
      rw [h1 (x, m') hm]; exact hI.honc m' x hx
  · intro m' hT a hA
    by_cases hm : m' = m
    · subst hm
      rw [Function.update_self, touchCore_hon, fA_eq_find P d hline]
      apply h5 (fun z => a z)
      · intro y hy
        have := hA.1 y none hy
        simpa using this
      · intro x hx
        apply hA.2 x
        rw [touchCore_hon]; exact hx
    · have hmst : (touchCore c m w).mst m' = c.mst m' := Function.update_of_ne hm _ _
      rw [hmst] at hT ⊢
      rw [Function.update_of_ne hm]
      apply hI.cons m' hT a
      refine ⟨fun y v hv => hA.1 y v ?_, fun x hx => hA.2 x ?_⟩
      · show w.2 (y, m') = some v
        rw [h1 (y, m') hm]; exact hv
      · rw [hmst]; exact hx

variable [Fintype G] [Fintype Msg]

/-- **Touch martingale** (pointwise in `ξ`): drawing the seed from `P.r0Dist` and walking the honest prefix
    lazily, with the ghost start recorded, averages the conditional weight back to its prior. -/
theorem touch_ev (P : Prm G D R)
    (m : Msg) (c : Core G Msg D) (g : Msg → R) (hU : (c.mst m).isU = true)
    (hc : ∀ y, c.cache (y, m) = none) (ξ : Msg → Sample G R) :
    expectedValue P.r0Dist (fun r0 => expectedValue (walk P m r0 P.T 0 c.cache)
      (fun w => wAll P (touchCore c m w) (Function.update g m r0) ξ)) = wAll P c g ξ := by
  have hstep : ∀ r0, expectedValue (walk P m r0 P.T 0 c.cache)
      (fun w => wAll P (touchCore c m w) (Function.update g m r0) ξ) =
      ((if (ξ m).2 = r0 then 1 else 0) * ∏ y, wNu P.accProb ((ξ m).1 y)) *
        ∏ m' ∈ Finset.univ.erase m, wMsg P c g m' (ξ m') := by
    intro r0
    rw [expectedValue_congr_of_support
      (g := fun w => wAll P (touchCore c m w) (Function.update g m r0) ξ)
      (h := fun w => ((if (ξ m).2 = r0 then 1 else 0) * ∏ y, wCell P.accProb w.2 w.1 m y ((ξ m).1 y)) *
        ∏ m' ∈ Finset.univ.erase m, wMsg P c g m' (ξ m'))]
    · rw [expectedValue_mul_const, ev_const_mul, walk_ev]
      congr 2
      refine Finset.prod_congr rfl fun y _ => ?_
      unfold wCell; rw [hc y]; simp only [reduceCtorEq, ↓reduceIte]
    · intro w hw
      obtain ⟨h1, -⟩ := walk_support P m r0 P.T 0 c.cache
        (by intro y v hv; rw [hc y] at hv; cases hv) w hw
      unfold wAll
      rw [prod_congr_at m (fun m' => wMsg P c g m' (ξ m'))
        (fun m' => wMsg P (touchCore c m w) (Function.update g m r0) m' (ξ m'))]
      · congr 1
        unfold wMsg
        rw [touchCore_isU, touchCore_hon, Function.update_self]
        rfl
      · intro m' hm'
        apply wMsg_congr
        · exact Function.update_of_ne hm' _ _
        · intro y; exact h1 (y, m') hm'
        · exact Function.update_of_ne hm' _ _
  simp_rw [hstep]
  rw [expectedValue_def, tsum_fintype]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  unfold wAll
  rw [← Finset.mul_prod_erase Finset.univ (fun m' => wMsg P c g m' (ξ m')) (Finset.mem_univ m)]
  simp only [wMsg, hU, ↓reduceIte]
  ring

end TouchInv

/-! ### 5. The representation -/

section Rep
variable [AddCommGroup G]

variable [Fintype G] [Fintype Msg]

/-- The eager value of a lazy state: average over the digest stream of `F` of the early hits so far
    plus the eager count on the projected tree. -/
noncomputable def Psi (F : ℕ → ℝ≥0∞) (P : Prm G D R) (d : R → ℕ → G) (all : List Msg) (adv : Adv G Msg D)
    (rem srem : ℕ) (c : Core G Msg D) (n : ℕ) (ξ : Msg → Sample G R) : ℝ≥0∞ :=
  expectedValue (sampleList P.dist n) fun ρ =>
    F (c.early.length + KC d P.T (toG all adv rem srem (memOf c) ρ) (fun _ => ∅) (doneSet c) ξ)

theorem Psi_congr (F : ℕ → ℝ≥0∞) (P : Prm G D R) (d : R → ℕ → G) (all : List Msg) (adv : Adv G Msg D)
    (rem srem : ℕ) (c c' : Core G Msg D) (n : ℕ) (ξ : Msg → Sample G R)
    (he : c'.early.length = c.early.length) (hd : doneSet c' = doneSet c) (hm : memOf c' = memOf c) :
    Psi F P d all adv rem srem c' n ξ = Psi F P d all adv rem srem c n ξ := by
  unfold Psi; rw [he, hd, hm]

/-- The statement proved by induction on the adversary. -/
def RepAt (F : ℕ → ℝ≥0∞) (P : Prm G D R) (d : R → ℕ → G) (all : List Msg) (adv : Adv G Msg D) (rem srem : ℕ) :
    Prop :=
  ∀ (c : Core G Msg D) (g : Msg → R) (n : ℕ), LzInv d P.T c g → rem ≤ n →
    expectedValue (run P adv rem srem ⟨c, [], []⟩) (fun s => F s.core.early.length) =
      ∑ ξ, wAll P c g ξ * Psi F P d all adv rem srem c n ξ

theorem sum_congr_supp (W Y Y' : (Msg → Sample G R) → ℝ≥0∞) (h : ∀ ξ, W ξ ≠ 0 → Y ξ = Y' ξ) :
    ∑ ξ, W ξ * Y ξ = ∑ ξ, W ξ * Y' ξ := by
  refine Finset.sum_congr rfl fun ξ _ => ?_
  by_cases hW : W ξ = 0
  · rw [hW, zero_mul, zero_mul]
  · rw [h ξ hW]

theorem rep_terminal (F : ℕ → ℝ≥0∞) (P : Prm G D R) (d : R → ℕ → G) (all : List Msg) (adv : Adv G Msg D)
    (rem srem : ℕ) (htoG : ∀ mem ρ, toG all adv rem srem mem ρ = signAll all)
    (hrun : ∀ s, run P adv rem srem s = pure s) : RepAt F P d all adv rem srem := by
  intro c g n _ _
  rw [hrun, expectedValue_pure]
  have hPsi : ∀ ξ, Psi F P d all adv rem srem c n ξ = F c.early.length := by
    intro ξ; unfold Psi
    simp only [htoG, Kc_signAll_empty, add_zero]
    exact ev_const _ _
  simp only [hPsi]
  rw [← Finset.sum_mul, sum_wAll _ (accProb_le_one P) c g, one_mul]

/-! #### Unfolding one step of `run` -/

/-- What follows the stream-free part of an `H_msg` query. -/
noncomputable def hqCont (P : Prm G D R) (m : Msg) (k : Option D → Adv G Msg D) (rem srem : ℕ)
    (F : ℕ → ℝ≥0∞) : HqPre G Msg D → ℝ≥0∞
  | .fin a c => expectedValue (run P (k a) rem srem ⟨c, [], []⟩) (fun s => F s.core.early.length)
  | .early x c => expectedValue P.dist (fun g =>
      expectedValue (run P (k (some g)) rem srem ⟨earlyUpd m x g c, [], []⟩) (fun s => F s.core.early.length))

/-- What follows the stream-free part of a signing query. -/
noncomputable def sgCont (P : Prm G D R) (m : Msg) (k : Option (G × D) → Adv G Msg D) (rem srem : ℕ)
    (F : ℕ → ℝ≥0∞) : SgPre G Msg D → ℝ≥0∞
  | .fin a c => expectedValue (run P (k a) rem srem ⟨c, [], []⟩) (fun s => F s.core.early.length)
  | .fresh x c => expectedValue P.dist (fun g =>
      expectedValue (run P (k (some (x, g))) rem srem ⟨freshUpd m x g c, [], []⟩)
        (fun s => F s.core.early.length))

theorem ev_run_hq (P : Prm G D R) (r : G) (m : Msg) (k : Option D → Adv G Msg D) (rem srem : ℕ)
    (c : Core G Msg D) (F : ℕ → ℝ≥0∞) :
    expectedValue (run P (.hq r m k) (rem + 1) srem ⟨c, [], []⟩) (fun s => F s.core.early.length) =
      expectedValue (touch P m c) (fun c1 => expectedValue (hqLookup P r m c1) (hqCont P m k rem srem F)) := by
  simp only [run, hqStep, hqPre, expectedValue_bind]
  congr 1; funext c1; congr 1; funext pre
  cases pre with
  | fin a c' => simp only [expectedValue_pure, hqCont]
  | early x c' => simp only [popOr, expectedValue_bind, expectedValue_pure, hqCont]

theorem ev_run_sign (P : Prm G D R) (m : Msg) (k : Option (G × D) → Adv G Msg D) (rem srem : ℕ)
    (c : Core G Msg D) (F : ℕ → ℝ≥0∞) :
    expectedValue (run P (.sign m k) (rem + 1) (srem + 1) ⟨c, [], []⟩) (fun s => F s.core.early.length) =
      expectedValue (touch P m c) (fun c1 => sgCont P m k rem srem F (signLookup m c1)) := by
  simp only [run, signStep, sgPre, expectedValue_bind, expectedValue_pure]
  congr 1; funext c1
  cases signLookup m c1 with
  | fin a c' => simp only [expectedValue_pure, sgCont]
  | fresh x c' => simp only [popOr, expectedValue_bind, expectedValue_pure, sgCont]

theorem ev_run_other (P : Prm G D R) (k : Adv G Msg D) (rem srem : ℕ) (c : Core G Msg D) (F : ℕ → ℝ≥0∞) :
    expectedValue (run P (.other k) (rem + 1) srem ⟨c, [], []⟩) (fun s => F s.core.early.length) =
      expectedValue P.oth (fun b =>
        expectedValue (run P k rem srem ⟨{ c with otherBad := c.otherBad || b }, [], []⟩)
          (fun s => F s.core.early.length)) := by
  simp only [run, otherStep, expectedValue_bind, expectedValue_pure]

/-! #### The `H_msg` step -/

variable (F : ℕ → ℝ≥0∞) (P : Prm G D R) (d : R → ℕ → G) (all : List Msg) (hall : ∀ m, m ∈ all)

include hall in
/-- Early hit: the query hits the hidden honest point of an unsigned message. -/
theorem hq_early (r : G) (m : Msg) (k : Option D → Adv G Msg D) (rem srem : ℕ)
    (IH : ∀ a, RepAt F P d all (k a) rem srem) (c1 : Core G Msg D) (g1 : Msg → R) (n : ℕ)
    (hI : LzInv d P.T c1 g1) (hm : c1.mst m = .hidden r) (hn : rem + 1 ≤ n) :
    hqCont P m k rem srem F (.early r c1) =
      ∑ ξ, wAll P c1 g1 ξ * Psi F P d all (.hq r m k) (rem + 1) srem c1 n ξ := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hT : (c1.mst m).isU = false := by rw [hm]; rfl
  have hc2 : ∀ g, LzInv d P.T (earlyUpd m r g c1) g1 := by
    intro g
    have hmst : ∀ m', ((earlyUpd m r g c1).mst m').hon = (c1.mst m').hon ∧
        ((earlyUpd m r g c1).mst m').isU = (c1.mst m').isU := by
      intro m'
      by_cases h : m' = m
      · subst h; simp [earlyUpd, hm, MState.hon, MState.isU]
      · simp [earlyUpd, Function.update_of_ne h]
    refine ⟨fun m' hU y => hI.ucache m' ((hmst m').2 ▸ hU) y,
      fun m' x hx => hI.honc m' x ((hmst m').1 ▸ hx), fun m' hU a hA => ?_⟩
    rw [(hmst m').1]
    exact hI.cons m' ((hmst m').2 ▸ hU) a ⟨hA.1, fun x hx => hA.2 x ((hmst m').1 ▸ hx)⟩
  have hW : ∀ g ξ, wAll P (earlyUpd m r g c1) g1 ξ = wAll P c1 g1 ξ := by
    intro g ξ
    unfold wAll
    refine Finset.prod_congr rfl fun m' _ => ?_
    by_cases h : m' = m
    · subst h
      exact wMsg_congr2 _ _ _ _ _ _ _ (by simp [earlyUpd, hm, MState.isU])
        (by simp [earlyUpd, hm, MState.hon]) (fun _ => rfl) rfl
    · exact wMsg_congr _ _ _ _ _ _ _ (by simp [earlyUpd, Function.update_of_ne h]) (fun _ => rfl) rfl
  simp only [hqCont]
  simp_rw [fun g => IH (some g) (earlyUpd m r g c1) g1 n' (hc2 g) (by omega), hW]
  rw [ev_sum]
  simp_rw [ev_const_mul]
  apply sum_congr_supp
  intro ξ hW0
  have hhon : honOf d P.T ξ m = some r := by
    rw [hon_of_supp _ d P.T c1 g1 ξ hI hW0 m hT, hm]; rfl
  have hacc : (ξ m).1 r = true := (acc_of_supp _ d P.T c1 g1 ξ hI hW0 m hT).2 r (by rw [hm]; rfl)
  have hmem : memOf c1 (r, m) = none := by simp [memOf, hm, MState.hon, MState.dig]
  have hnd : m ∉ doneSet c1 := by rw [mem_doneSet, hm]; simp [MState.isDone]
  unfold Psi
  rw [ev_sampleList_succ]
  congr 1; funext g; congr 1; funext ρ
  rw [KC_toG_hq_pop d P.T all r m k rem srem (memOf c1) g ρ _ _ ξ hacc hmem,
    Kc_hit d P.T ξ m r hhon _ _ (fun _ => ∅) _ (SA_toG all hall _ _ _ _ _ _) hnd
      (by simp) (fun m' hm' => by simp [Function.update_of_ne hm'])]
  have he : (earlyUpd m r g c1).early.length = c1.early.length + 1 := by simp [earlyUpd]
  have hd : doneSet (earlyUpd m r g c1) = insert m (doneSet c1) := by
    ext m'
    rw [mem_doneSet, Finset.mem_insert, mem_doneSet]
    by_cases h : m' = m
    · subst h; simp [earlyUpd, MState.isDone]
    · simp only [earlyUpd, Function.update_of_ne h, h, false_or]
  have hmo : memOf (earlyUpd m r g c1) = Function.update (memOf c1) (r, m) (some g) :=
    memOf_honUpd c1 m r g _ (by rw [hm]; rfl) rfl rfl _ _ _
  rw [he, hd, hmo, Nat.add_assoc, Nat.add_comm 1]

/-- The query hits the honest point of a message whose digest is already revealed. -/
theorem hq_known (r : G) (m : Msg) (k : Option D → Adv G Msg D) (rem srem : ℕ)
    (IH : ∀ a, RepAt F P d all (k a) rem srem) (c1 : Core G Msg D) (g1 : Msg → R) (n : ℕ)
    (hI : LzInv d P.T c1 g1) (g : D) (hhon : (c1.mst m).hon = some r) (hdig : (c1.mst m).dig = some g)
    (hdone : (c1.mst m).isDone = true) (hT : (c1.mst m).isU = false) (hn : rem + 1 ≤ n) :
    hqCont P m k rem srem F (.fin (some g) c1) =
      ∑ ξ, wAll P c1 g1 ξ * Psi F P d all (.hq r m k) (rem + 1) srem c1 n ξ := by
  simp only [hqCont]
  rw [IH (some g) c1 g1 n hI (by omega)]
  apply sum_congr_supp
  intro ξ hW0
  have hacc : (ξ m).1 r = true := (acc_of_supp _ d P.T c1 g1 ξ hI hW0 m hT).2 r hhon
  have hmem : memOf c1 (r, m) = some g := by simp [memOf, hhon, hdig]
  have hd : m ∈ doneSet c1 := by simp [doneSet, hdone]
  unfold Psi
  congr 1; funext ρ
  rw [KC_toG_hq_mem d P.T all r m k rem srem (memOf c1) ρ _ _ ξ g hacc hmem,
    KC_ins_irrel d P.T ξ _ _ _ m r (Or.inr hd)]

omit [Fintype G] [Fintype Msg] in
theorem hqFresh_none (c : Core G Msg D) (r : G) (m : Msg) (hc : c.cache (r, m) = none) :
    hqLookup.hqFresh P r m c = P.acc >>= fun b =>
      if b then P.dist >>= fun g => pure (.fin (some g) (freshT c r m g)) else pure (.fin none (freshF c r m)) := by
  unfold hqLookup.hqFresh; rw [hc]; rfl

omit [Fintype G] [Fintype Msg] in
theorem hqFresh_some (c : Core G Msg D) (r : G) (m : Msg) (a : Option D) (hc : c.cache (r, m) = some a) :
    hqLookup.hqFresh P r m c = pure (.fin a c) := by
  unfold hqLookup.hqFresh; rw [hc]

theorem lzInv_cache (c c' : Core G Msg D) (g1 : Msg → R) (r : G) (m : Msg) (v : Option D)
    (hI : LzInv d P.T c g1) (hT : (c.mst m).isU = false) (hr : (c.mst m).hon ≠ some r)
    (hc : c.cache (r, m) = none)
    (hcache : c'.cache = Function.update c.cache (r, m) (some v)) (hmst : c'.mst = c.mst) :
    LzInv d P.T c' g1 := by
  refine ⟨fun m' hU y => ?_, fun m' x hx => ?_, fun m' hU a hA => ?_⟩
  · rw [hmst] at hU
    have hne : (y, m') ≠ (r, m) := by
      intro h; obtain ⟨-, rfl⟩ := Prod.mk.inj h; rw [hT] at hU; cases hU
    rw [hcache, Function.update_of_ne hne]; exact hI.ucache m' hU y
  · rw [hmst] at hx
    have hne : (x, m') ≠ (r, m) := by
      intro h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact hr hx
    rw [hcache, Function.update_of_ne hne]; exact hI.honc m' x hx
  · rw [hmst] at hU ⊢
    apply hI.cons m' hU a
    refine ⟨fun y v' hv' => hA.1 y v' ?_, fun x hx => hA.2 x (by rw [hmst]; exact hx)⟩
    have hne : (y, m') ≠ (r, m) := by
      intro h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rw [hc] at hv'; cases hv'
    rw [hcache, Function.update_of_ne hne]; exact hv'

/-- **Fresh-bit martingale** (pointwise in `ξ`). -/
theorem wAll_fresh (c c1 c2 : Core G Msg D) (g1 : Msg → R) (r : G) (m : Msg) (vT : D)
    (hT : (c.mst m).isU = false) (hr : (c.mst m).hon ≠ some r) (hc : c.cache (r, m) = none)
    (h1c : c1.cache = Function.update c.cache (r, m) (some (some vT))) (h1m : c1.mst = c.mst)
    (h2c : c2.cache = Function.update c.cache (r, m) (some none)) (h2m : c2.mst = c.mst)
    (ξ : Msg → Sample G R) :
    wAll P c g1 ξ = P.accProb * wAll P c1 g1 ξ + (1 - P.accProb) * wAll P c2 g1 ξ := by
  unfold wAll
  apply prod_split_at m
  · intro m' hm'
    have hcell : ∀ v y ω, wCell P.accProb (Function.update c.cache (r, m) v) (c.mst m').hon m' y ω =
        wCell P.accProb c.cache (c.mst m').hon m' y ω := fun v y ω =>
      wCell_update_ne _ _ _ _ _ _ _ _ (by intro h; exact hm' (Prod.mk.inj h).2)
    constructor
    · unfold wMsg; simp only [h1c, h1m, hcell]
    · unfold wMsg; simp only [h2c, h2m, hcell]
  · unfold wMsg
    simp only [h1c, h1m, h2c, h2m, hT, Bool.false_eq_true, ↓reduceIte]
    rw [prod_split_at r (fun y => wCell P.accProb c.cache (c.mst m).hon m y ((ξ m).1 y))
      (fun y => wCell P.accProb (Function.update c.cache (r, m) (some (some vT))) (c.mst m).hon m y ((ξ m).1 y))
      (fun y => wCell P.accProb (Function.update c.cache (r, m) (some none)) (c.mst m).hon m y ((ξ m).1 y))
      P.accProb]
    · ring
    · intro y hy
      exact ⟨wCell_update_ne _ _ _ _ _ _ _ _ (by intro h; exact hy (Prod.mk.inj h).1),
        wCell_update_ne _ _ _ _ _ _ _ _ (by intro h; exact hy (Prod.mk.inj h).1)⟩
    · unfold wCell
      rw [hc, Function.update_self, Function.update_self]
      simp only [hr, ↓reduceIte, Option.isSome_some, Option.isSome_none]
      exact wNu_split _ _

theorem wAll_freshT (c : Core G Msg D) (g1 : Msg → R) (r : G) (m : Msg) (g g' : D)
    (ξ : Msg → Sample G R) :
    wAll P (freshT c r m g) g1 ξ = wAll P (freshT c r m g') g1 ξ := by
  unfold wAll
  refine Finset.prod_congr rfl fun m' _ => ?_
  unfold wMsg freshT
  dsimp only
  congr 2
  refine Finset.prod_congr rfl fun y _ => ?_
  unfold wCell
  by_cases h : (y, m') = (r, m)
  · rw [h, Function.update_self, Function.update_self]; rfl
  · rw [Function.update_of_ne h, Function.update_of_ne h]

/-- A query that is not at the honest point: cached, or one fresh acceptance bit. -/
theorem hq_fresh (r : G) (m : Msg) (k : Option D → Adv G Msg D) (rem srem : ℕ)
    (IH : ∀ a, RepAt F P d all (k a) rem srem) (c1 : Core G Msg D) (g1 : Msg → R) (n : ℕ)
    (hI : LzInv d P.T c1 g1) (hT : (c1.mst m).isU = false) (hr : (c1.mst m).hon ≠ some r)
    (hn : rem + 1 ≤ n) :
    expectedValue (hqLookup.hqFresh P r m c1) (hqCont P m k rem srem F) =
      ∑ ξ, wAll P c1 g1 ξ * Psi F P d all (.hq r m k) (rem + 1) srem c1 n ξ := by
  cases hc : c1.cache (r, m) with
  | some a =>
    rw [hqFresh_some P c1 r m a hc, expectedValue_pure]
    simp only [hqCont]
    rw [IH a c1 g1 n hI (by omega)]
    apply sum_congr_supp
    intro ξ hW0
    have hhon : honOf d P.T ξ m ≠ some r := by rw [hon_of_supp _ d P.T c1 g1 ξ hI hW0 m hT]; exact hr
    have hacc : (ξ m).1 r = a.isSome := (acc_of_supp _ d P.T c1 g1 ξ hI hW0 m hT).1 r a hc
    have hmem : memOf c1 (r, m) = a := by simp [memOf, hr, hc]
    unfold Psi
    congr 1; funext ρ
    cases a with
    | none =>
      rw [KC_toG_hq_rej d P.T all r m k rem srem (memOf c1) ρ _ _ ξ hacc,
        KC_ins_irrel d P.T ξ _ _ _ m r (Or.inl hhon)]
    | some g =>
      rw [KC_toG_hq_mem d P.T all r m k rem srem (memOf c1) ρ _ _ ξ g hacc hmem,
        KC_ins_irrel d P.T ξ _ _ _ m r (Or.inl hhon)]
  | none =>
    classical
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hinvT : ∀ g, LzInv d P.T (freshT c1 r m g) g1 := fun g =>
      lzInv_cache P d c1 _ g1 r m (some g) hI hT hr hc rfl rfl
    have hinvF : LzInv d P.T (freshF c1 r m) g1 := lzInv_cache P d c1 _ g1 r m none hI hT hr hc rfl rfl
    -- the lazy side
    rw [hqFresh_none P c1 r m hc, expectedValue_bind, ev_bool]
    simp only [↓reduceIte, Bool.false_eq_true, expectedValue_bind, expectedValue_pure, hqCont]
    simp_rw [fun g => IH (some g) (freshT c1 r m g) g1 n' (hinvT g) (by omega)]
    rw [IH none (freshF c1 r m) g1 (n' + 1) hinvF (by omega)]
    -- the eager side
    have hPT : ∀ g ξ, wAll P (freshT c1 r m g) g1 ξ ≠ 0 →
        Psi F P d all (.hq r m k) (rem + 1) srem c1 (n' + 1) ξ =
          expectedValue P.dist (fun g' => Psi F P d all (k (some g')) rem srem (freshT c1 r m g') n' ξ) := by
      intro g ξ hW0
      have hT' : ((freshT c1 r m g).mst m).isU = false := hT
      have hhon : honOf d P.T ξ m ≠ some r := by
        rw [hon_of_supp _ d P.T (freshT c1 r m g) g1 ξ (hinvT g) hW0 m hT']; exact hr
      have hacc : (ξ m).1 r = true := by
        have := (acc_of_supp _ d P.T (freshT c1 r m g) g1 ξ (hinvT g) hW0 m hT').1 r (some g)
          (by simp [freshT])
        simpa using this
      have hmem : memOf c1 (r, m) = none := by simp [memOf, hr, hc]
      unfold Psi
      rw [ev_sampleList_succ]
      congr 1; funext g'; congr 1; funext ρ
      rw [KC_toG_hq_pop d P.T all r m k rem srem (memOf c1) g' ρ _ _ ξ hacc hmem,
        KC_ins_irrel d P.T ξ _ _ _ m r (Or.inl hhon),
        memOf_cache c1 (freshT c1 r m g') r m (some g') hr rfl rfl,
        doneSet_mst c1 (freshT c1 r m g') rfl]
      rfl
    have hPF : ∀ ξ, wAll P (freshF c1 r m) g1 ξ ≠ 0 →
        Psi F P d all (.hq r m k) (rem + 1) srem c1 (n' + 1) ξ =
          Psi F P d all (k none) rem srem (freshF c1 r m) (n' + 1) ξ := by
      intro ξ hW0
      have hT' : ((freshF c1 r m).mst m).isU = false := hT
      have hhon : honOf d P.T ξ m ≠ some r := by
        rw [hon_of_supp _ d P.T (freshF c1 r m) g1 ξ hinvF hW0 m hT']; exact hr
      have hacc : (ξ m).1 r = false := by
        have := (acc_of_supp _ d P.T (freshF c1 r m) g1 ξ hinvF hW0 m hT').1 r none (by simp [freshF])
        simpa using this
      have hmo : memOf (freshF c1 r m) = memOf c1 := by
        rw [memOf_cache c1 (freshF c1 r m) r m none hr rfl rfl]
        funext z
        by_cases hz : z = (r, m)
        · subst hz; simp [memOf, hr, hc]
        · rw [Function.update_of_ne hz]
      unfold Psi
      congr 1; funext ρ
      rw [KC_toG_hq_rej d P.T all r m k rem srem (memOf c1) ρ _ _ ξ hacc,
        KC_ins_irrel d P.T ξ _ _ _ m r (Or.inl hhon), hmo, doneSet_mst c1 (freshF c1 r m) rfl]
      rfl
    -- combine: the conditional weight splits on the fresh bit
    have hL : ∀ ξ, wAll P c1 g1 ξ =
        P.accProb * expectedValue P.dist (fun g => wAll P (freshT c1 r m g) g1 ξ) +
          (1 - P.accProb) * wAll P (freshF c1 r m) g1 ξ := by
      intro ξ
      have h : wAll P c1 g1 ξ = expectedValue P.dist (fun g =>
          P.accProb * wAll P (freshT c1 r m g) g1 ξ + (1 - P.accProb) * wAll P (freshF c1 r m) g1 ξ) := by
        rw [show (fun g => P.accProb * wAll P (freshT c1 r m g) g1 ξ +
            (1 - P.accProb) * wAll P (freshF c1 r m) g1 ξ) = fun _ => wAll P c1 g1 ξ from
          funext fun g => (wAll_fresh P c1 (freshT c1 r m g) (freshF c1 r m) g1 r m g hT hr hc rfl rfl rfl rfl ξ).symm,
          ev_const]
      rw [h, expectedValue_add, ev_const_mul, ev_const]
    simp_rw [hL, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    congr 2
    · rw [ev_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rcases Classical.em (∃ g0, wAll P (freshT c1 r m g0) g1 ξ ≠ 0) with hW0 | hW0
      · obtain ⟨g0, hg0⟩ := hW0
        have hconst : ∀ g, wAll P (freshT c1 r m g) g1 ξ = wAll P (freshT c1 r m g0) g1 ξ :=
          fun g => wAll_freshT P c1 g1 r m g g0 ξ
        simp_rw [hconst]
        rw [ev_const_mul, ev_const, hPT g0 ξ hg0]
      · push Not at hW0
        simp only [hW0, zero_mul, ev_const]
    · exact (sum_congr_supp _ _ _ hPF).symm

omit [Fintype G] [Fintype Msg] in
theorem lzInv_of_view {c c' : Core G Msg D} {g1 : Msg → R} (h : SameView c c') (hI : LzInv d P.T c g1) :
    LzInv d P.T c' g1 := by
  obtain ⟨hc, -, hv⟩ := h
  refine ⟨fun m' hU y => ?_, fun m' x hx => ?_, fun m' hU a hA => ?_⟩
  · rw [hc]; exact hI.ucache m' ((hv m').1 ▸ hU) y
  · rw [hc]; exact hI.honc m' x ((hv m').2.1 ▸ hx)
  · rw [(hv m').2.1]
    exact hI.cons m' ((hv m').1 ▸ hU) a ⟨fun y v hy => hA.1 y v (by rw [hc]; exact hy),
      fun x hx => hA.2 x (by rw [(hv m').2.1]; exact hx)⟩

theorem wAll_of_view {c c' : Core G Msg D} (h : SameView c c') (P₀ : Prm G D R) (g1 : Msg → R)
    (ξ : Msg → Sample G R) : wAll P₀ c' g1 ξ = wAll P₀ c g1 ξ := by
  obtain ⟨hc, -, hv⟩ := h
  unfold wAll
  exact Finset.prod_congr rfl fun m' _ =>
    wMsg_congr2 _ _ _ _ _ _ _ (hv m').1 (hv m').2.1 (fun y => by rw [hc]) rfl

theorem Psi_of_view {c c' : Core G Msg D} (h : SameView c c') (adv : Adv G Msg D) (rem srem n : ℕ)
    (ξ : Msg → Sample G R) : Psi F P d all adv rem srem c' n ξ = Psi F P d all adv rem srem c n ξ :=
  Psi_congr F P d all adv rem srem c c' n ξ (by rw [h.2.1]) (doneSet_of_view h) (memOf_of_view h)

/-! #### Dispatch of an `H_msg` query after the first touch -/

omit [Fintype G] [Fintype Msg] in
theorem hqLookup_eq_fresh (r : G) (m : Msg) (c : Core G Msg D) (h : (c.mst m).hon ≠ some r) :
    hqLookup P r m c = hqLookup.hqFresh P r m c := by
  unfold hqLookup
  cases hm : c.mst m with
  | untouched => rfl
  | noHon => rfl
  | hidden x =>
    have : r ≠ x := by intro e; apply h; rw [hm, e]; rfl
    simp only [this, ↓reduceIte]
  | earlyHit x g kk =>
    have : r ≠ x := by intro e; apply h; rw [hm, e]; rfl
    simp only [this, ↓reduceIte]
  | signedFresh x g =>
    have : r ≠ x := by intro e; apply h; rw [hm, e]; rfl
    simp only [this, ↓reduceIte]
  | signedEarly x g kk =>
    have : r ≠ x := by intro e; apply h; rw [hm, e]; rfl
    simp only [this, ↓reduceIte]

include hall in
theorem hq_post (r : G) (m : Msg) (k : Option D → Adv G Msg D) (rem srem : ℕ)
    (IH : ∀ a, RepAt F P d all (k a) rem srem) (c1 : Core G Msg D) (g1 : Msg → R) (n : ℕ)
    (hI : LzInv d P.T c1 g1) (hT : (c1.mst m).isU = false) (hn : rem + 1 ≤ n) :
    expectedValue (hqLookup P r m c1) (hqCont P m k rem srem F) =
      ∑ ξ, wAll P c1 g1 ξ * Psi F P d all (.hq r m k) (rem + 1) srem c1 n ξ := by
  by_cases hr : (c1.mst m).hon = some r
  · cases hm : c1.mst m with
    | untouched => rw [hm] at hT; cases hT
    | noHon => rw [hm] at hr; cases hr
    | hidden x =>
      rw [hm] at hr; obtain rfl : x = r := Option.some.inj hr
      have hl : hqLookup P x m c1 = pure (.early x c1) := by
        unfold hqLookup; rw [hm]; simp
      rw [hl, expectedValue_pure]
      exact hq_early F P d all hall x m k rem srem IH c1 g1 n hI hm hn
    | earlyHit x g kk =>
      rw [hm] at hr; obtain rfl : x = r := Option.some.inj hr
      have hl : hqLookup P x m c1 = pure (.fin (some g) c1) := by
        unfold hqLookup; rw [hm]; simp
      rw [hl, expectedValue_pure]
      exact hq_known F P d all x m k rem srem IH c1 g1 n hI g (by rw [hm]; rfl) (by rw [hm]; rfl)
        (by rw [hm]; rfl) hT hn
    | signedFresh x g =>
      rw [hm] at hr; obtain rfl : x = r := Option.some.inj hr
      have hl : hqLookup P x m c1 = pure (.fin (some g) c1) := by
        unfold hqLookup; rw [hm]; simp
      rw [hl, expectedValue_pure]
      exact hq_known F P d all x m k rem srem IH c1 g1 n hI g (by rw [hm]; rfl) (by rw [hm]; rfl)
        (by rw [hm]; rfl) hT hn
    | signedEarly x g kk =>
      rw [hm] at hr; obtain rfl : x = r := Option.some.inj hr
      have hl : hqLookup P x m c1 = pure (.fin (some g) c1) := by
        unfold hqLookup; rw [hm]; simp
      rw [hl, expectedValue_pure]
      exact hq_known F P d all x m k rem srem IH c1 g1 n hI g (by rw [hm]; rfl) (by rw [hm]; rfl)
        (by rw [hm]; rfl) hT hn
  · rw [hqLookup_eq_fresh P r m c1 hr]
    exact hq_fresh F P d all r m k rem srem IH c1 g1 n hI hT hr hn

/-! #### The signing step -/

include hall in
theorem sign_post (m : Msg) (k : Option (G × D) → Adv G Msg D) (rem srem : ℕ)
    (IH : ∀ a, RepAt F P d all (k a) rem srem) (c1 : Core G Msg D) (g1 : Msg → R) (n : ℕ)
    (hI : LzInv d P.T c1 g1) (hT : (c1.mst m).isU = false) (hn : rem + 1 ≤ n) :
    sgCont P m k rem srem F (signLookup m c1) =
      ∑ ξ, wAll P c1 g1 ξ * Psi F P d all (.sign m k) (rem + 1) (srem + 1) c1 n ξ := by
  -- the closed cases: the signature is already determined, no digest is drawn
  have hclosed : ∀ (x : G) (g : D) (c2 : Core G Msg D), SameView c1 c2 →
      (c1.mst m).hon = some x → (c1.mst m).dig = some g → (c1.mst m).isDone = true →
      sgCont P m k rem srem F (.fin (some (x, g)) c2) =
        ∑ ξ, wAll P c1 g1 ξ * Psi F P d all (.sign m k) (rem + 1) (srem + 1) c1 n ξ := by
    intro x g c2 hv hx hg hdn
    simp only [sgCont]
    rw [IH (some (x, g)) c2 g1 n (lzInv_of_view P d hv hI) (by omega)]
    simp_rw [wAll_of_view hv, Psi_of_view F P d all hv]
    apply sum_congr_supp
    intro ξ hW0
    have hhon : honOf d P.T ξ m = some x := by rw [hon_of_supp _ d P.T c1 g1 ξ hI hW0 m hT, hx]
    have hmem : memOf c1 (x, m) = some g := by simp [memOf, hx, hg]
    have hd : m ∈ doneSet c1 := by rw [mem_doneSet]; exact hdn
    unfold Psi
    congr 1; funext ρ
    rw [KC_toG_sign_mem d P.T all m k rem srem (memOf c1) ρ _ ξ x g hhon hmem,
      Finset.insert_eq_of_mem hd]
  have hview_refl : SameView c1 c1 := ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  cases hm : c1.mst m with
  | untouched => rw [hm] at hT; cases hT
  | noHon =>
    have hsl : signLookup m c1 = .fin none c1 := by unfold signLookup; rw [hm]
    rw [hsl]
    simp only [sgCont]
    rw [IH none c1 g1 n hI (by omega)]
    apply sum_congr_supp
    intro ξ hW0
    have hhon : honOf d P.T ξ m = none := by rw [hon_of_supp _ d P.T c1 g1 ξ hI hW0 m hT, hm]; rfl
    unfold Psi
    congr 1; funext ρ
    rw [KC_toG_sign_none d P.T all m k rem srem (memOf c1) ρ _ ξ hhon, KC_ins_dead d P.T ξ _ _ _ m hhon]
  | hidden x =>
    have hsl : signLookup m c1 = .fresh x c1 := by unfold signLookup; rw [hm]
    rw [hsl]
    simp only [sgCont]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hc2 : ∀ g, LzInv d P.T (freshUpd m x g c1) g1 := by
      intro g
      refine ⟨fun m' hU y => ?_, fun m' x' hx' => ?_, fun m' hU a hA => ?_⟩
      · by_cases h : m' = m
        · subst h; simp [freshUpd, MState.isU] at hU
        · exact hI.ucache m' (by simpa [freshUpd, Function.update_of_ne h] using hU) y
      · by_cases h : m' = m
        · subst h
          have : x' = x := by simpa [freshUpd, MState.hon] using hx'.symm
          subst this
          exact hI.honc m' x' (by rw [hm]; rfl)
        · exact hI.honc m' x' (by simpa [freshUpd, Function.update_of_ne h] using hx')
      · by_cases h : m' = m
        · subst h
          have hh : ((freshUpd m' x g c1).mst m').hon = (c1.mst m').hon := by
            simp [freshUpd, hm, MState.hon]
          rw [hh]
          exact hI.cons m' hT a ⟨hA.1, fun x' hx' => hA.2 x' (by rw [hh]; exact hx')⟩
        · have hh : (freshUpd m x g c1).mst m' = c1.mst m' := by simp [freshUpd, Function.update_of_ne h]
          rw [hh] at hU ⊢
          exact hI.cons m' hU a ⟨hA.1, fun x' hx' => hA.2 x' (by rw [hh]; exact hx')⟩
    have hW : ∀ g ξ, wAll P (freshUpd m x g c1) g1 ξ = wAll P c1 g1 ξ := by
      intro g ξ
      unfold wAll
      refine Finset.prod_congr rfl fun m' _ => ?_
      by_cases h : m' = m
      · subst h
        exact wMsg_congr2 _ _ _ _ _ _ _ (by simp [freshUpd, hm, MState.isU])
          (by simp [freshUpd, hm, MState.hon]) (fun _ => rfl) rfl
      · exact wMsg_congr _ _ _ _ _ _ _ (by simp [freshUpd, Function.update_of_ne h]) (fun _ => rfl) rfl
    simp_rw [fun g => IH (some (x, g)) (freshUpd m x g c1) g1 n' (hc2 g) (by omega), hW]
    rw [ev_sum]
    simp_rw [ev_const_mul]
    apply sum_congr_supp
    intro ξ hW0
    have hhon : honOf d P.T ξ m = some x := by rw [hon_of_supp _ d P.T c1 g1 ξ hI hW0 m hT, hm]; rfl
    have hmem : memOf c1 (x, m) = none := by simp [memOf, hm, MState.hon, MState.dig]
    unfold Psi
    rw [ev_sampleList_succ]
    congr 1; funext g; congr 1; funext ρ
    rw [KC_toG_sign_pop d P.T all m k rem srem (memOf c1) g ρ _ ξ x hhon hmem]
    have hd : doneSet (freshUpd m x g c1) = insert m (doneSet c1) := by
      ext m'
      rw [mem_doneSet, Finset.mem_insert, mem_doneSet]
      by_cases h : m' = m
      · subst h; simp [freshUpd, MState.isDone]
      · simp only [freshUpd, Function.update_of_ne h, h, false_or]
    have hmo : memOf (freshUpd m x g c1) = Function.update (memOf c1) (x, m) (some g) :=
      memOf_honUpd c1 m x g _ (by rw [hm]; rfl) rfl rfl _ _ _
    rw [hd, hmo]
    rfl
  | earlyHit x g kk =>
    have hsl : signLookup m c1 = .fin (some (x, g))
        { c1 with mst := Function.update c1.mst m (.signedEarly x g kk), sd := g :: c1.sd } := by
      unfold signLookup; rw [hm]
    rw [hsl]
    apply hclosed x g _ _ (by rw [hm]; rfl) (by rw [hm]; rfl) (by rw [hm]; rfl)
    refine ⟨rfl, rfl, fun m' => ?_⟩
    by_cases h : m' = m
    · subst h; simp [hm, MState.isU, MState.hon, MState.dig, MState.isDone]
    · simp [Function.update_of_ne h]
  | signedFresh x g =>
    have hsl : signLookup m c1 = .fin (some (x, g)) c1 := by unfold signLookup; rw [hm]
    rw [hsl]
    exact hclosed x g c1 hview_refl (by rw [hm]; rfl) (by rw [hm]; rfl) (by rw [hm]; rfl)
  | signedEarly x g kk =>
    have hsl : signLookup m c1 = .fin (some (x, g)) c1 := by unfold signLookup; rw [hm]
    rw [hsl]
    exact hclosed x g c1 hview_refl (by rw [hm]; rfl) (by rw [hm]; rfl) (by rw [hm]; rfl)

/-! #### The touch step and the main induction -/

theorem touch_view (m : Msg) (c : Core G Msg D) (g : Msg → R) (hI : LzInv d P.T c g)
    (c1 : Core G Msg D) (hc1 : c1 ∈ support (touch P m c)) :
    c1.early = c.early ∧ doneSet c1 = doneSet c ∧ memOf c1 = memOf c ∧ (c1.mst m).isU = false := by
  cases hU : (c.mst m).isU
  · rw [touch_touched P m c hU] at hc1
    simp only [support_pure, Set.mem_singleton_iff] at hc1
    subst hc1; exact ⟨rfl, rfl, rfl, hU⟩
  · rw [touch_untouched P m c hU] at hc1
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hc1
    obtain ⟨r0, -, w, hw, rfl⟩ := hc1
    obtain ⟨h1, -, h3, -, -⟩ := walk_support P m r0 P.T 0 c.cache
      (by intro y v hv; rw [hI.ucache m hU y] at hv; cases hv) w hw
    have hum := mst_eq_untouched hU
    refine ⟨rfl, ?_, ?_, touchCore_isU c m w⟩
    · ext m'
      rw [mem_doneSet, mem_doneSet]
      by_cases h : m' = m
      · subst h; rw [touchCore_isDone, hum]; rfl
      · simp only [touchCore, Function.update_of_ne h]
    · funext z
      obtain ⟨z1, z2⟩ := z
      by_cases h : z2 = m
      · subst h
        have hcz : memOf c (z1, z2) = none := by
          simp [memOf, hum, MState.hon, hI.ucache z2 hU z1]
        rw [hcz]
        unfold memOf
        simp only [touchCore_hon, touchCore_dig]
        split_ifs
        · rfl
        · show (w.2 (z1, z2)).join = none
          cases hw2 : w.2 (z1, z2) with
          | none => rfl
          | some v => rw [h3 z1 v hw2]; rfl
      · have hmst : (touchCore c m w).mst z2 = c.mst z2 := Function.update_of_ne h _ _
        unfold memOf
        dsimp only
        rw [hmst]
        show (if (c.mst z2).hon = some z1 then (c.mst z2).dig else (w.2 (z1, z2)).join) = _
        rw [h1 (z1, z2) h]

theorem touch_rep (hline : P.line = d)
    (m : Msg) (c : Core G Msg D)
    (g : Msg → R) (hI : LzInv d P.T c g) (X : Core G Msg D → ℝ≥0∞) (Y : (Msg → Sample G R) → ℝ≥0∞)
    (hX : ∀ c1 ∈ support (touch P m c), ∀ g1, LzInv d P.T c1 g1 →
      X c1 = ∑ ξ, wAll P c1 g1 ξ * Y ξ) :
    expectedValue (touch P m c) X = ∑ ξ, wAll P c g ξ * Y ξ := by
  cases hU : (c.mst m).isU
  · rw [touch_touched P m c hU, expectedValue_pure]
    exact hX c (by rw [touch_touched P m c hU]; simp) g hI
  · have hmem : ∀ r0, r0 ∈ support P.r0Dist → ∀ w ∈ support (walk P m r0 P.T 0 c.cache),
        touchCore c m w ∈ support (touch P m c) := by
      intro r0 hr w hw
      rw [touch_untouched P m c hU, mem_support_bind_iff]
      refine ⟨r0, hr, ?_⟩
      rw [mem_support_bind_iff]
      exact ⟨w, hw, by simp⟩
    rw [touch_untouched P m c hU, expectedValue_bind]
    rw [expectedValue_congr_of_support (h := fun r0 => ∑ ξ, expectedValue (walk P m r0 P.T 0 c.cache)
      (fun w => wAll P (touchCore c m w) (Function.update g m r0) ξ) * Y ξ)]
    · rw [ev_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [expectedValue_mul_const, touch_ev P m c g hU (hI.ucache m hU) ξ]
    · intro r0 hr
      rw [expectedValue_bind]
      simp only [expectedValue_pure]
      rw [expectedValue_congr_of_support
        (h := fun w => ∑ ξ, wAll P (touchCore c m w) (Function.update g m r0) ξ * Y ξ)]
      · rw [ev_sum]
        refine Finset.sum_congr rfl fun ξ _ => ?_
        rw [expectedValue_mul_const]
      · intro w hw
        exact hX _ (hmem r0 hr w hw) _ (touch_inv P d hline m c g hI hU r0 w hw)

theorem rep_other (k : Adv G Msg D) (rem srem : ℕ) (IH : RepAt F P d all k rem srem) :
    RepAt F P d all (.other k) (rem + 1) srem := by
  intro c g n hI hn
  rw [ev_run_other]
  have h : ∀ b, expectedValue (run P k rem srem ⟨{ c with otherBad := c.otherBad || b }, [], []⟩)
      (fun s => F s.core.early.length) = ∑ ξ, wAll P c g ξ * Psi F P d all k rem srem c n ξ :=
    fun b => IH { c with otherBad := c.otherBad || b } g n ⟨hI.1, hI.2, hI.3⟩ (by omega)
  simp_rw [h]
  rw [ev_const]
  rfl

include hall in
/-- **Lazy = eager** (EXT-10 §3.4 steps 1–3): for every adversary and every lazy state with a ghost
    start map satisfying `LzInv`, the law of the early-hit count of `R97.run` (both streams empty) is
    the stream average of the conditional-weight average of `c.early.length + Kc(toG …)`. -/
theorem main_rep (hline : P.line = d)
    :
    ∀ (adv : Adv G Msg D) (rem srem : ℕ), RepAt F P d all adv rem srem := by
  intro adv
  induction adv with
  | done =>
    intro rem srem
    exact rep_terminal F P d all _ rem srem (fun _ _ => toG_done _ _ _ _ _) (fun _ => rfl)
  | hq r m k ih =>
    intro rem srem
    cases rem with
    | zero => exact rep_terminal F P d all _ 0 srem (fun _ _ => toG_hq_zero _ _ _ _ _ _ _) (fun _ => rfl)
    | succ rem =>
      intro c g n hI hn
      rw [ev_run_hq]
      apply touch_rep P d hline m c g hI
      intro c1 hc1 g1 hI1
      obtain ⟨he, hd, hmo, hT⟩ := touch_view P d m c g hI c1 hc1
      rw [hq_post F P d all hall r m k rem srem (fun a => ih a rem srem) c1 g1 n hI1 hT hn]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [Psi_congr F P d all _ _ _ c c1 n ξ (by rw [he]) hd hmo]
  | sign m k ih =>
    intro rem srem
    cases rem with
    | zero =>
      exact rep_terminal F P d all _ 0 srem (fun _ _ => toG_sign_zero _ _ _ _ _ _ _ (Or.inl rfl))
        (fun _ => rfl)
    | succ rem =>
      cases srem with
      | zero =>
        exact rep_terminal F P d all _ (rem + 1) 0 (fun _ _ => toG_sign_zero _ _ _ _ _ _ _ (Or.inr rfl))
          (fun _ => rfl)
      | succ srem =>
        intro c g n hI hn
        rw [ev_run_sign]
        apply touch_rep P d hline m c g hI
        intro c1 hc1 g1 hI1
        obtain ⟨he, hd, hmo, hT⟩ := touch_view P d m c g hI c1 hc1
        rw [sign_post F P d all hall m k rem srem (fun a => ih a rem srem) c1 g1 n hI1 hT hn]
        refine Finset.sum_congr rfl fun ξ _ => ?_
        rw [Psi_congr F P d all _ _ _ c c1 n ξ (by rw [he]) hd hmo]
  | other k ih =>
    intro rem srem
    cases rem with
    | zero => exact rep_terminal F P d all _ 0 srem (fun _ _ => toG_other_zero _ _ _ _ _) (fun _ => rfl)
    | succ rem => exact rep_other F P d all k rem srem (ih rem srem)

end Rep

end ShrincsGolfCandidate.S54.DetFM

/-! Factorial moments for the private-step detached game. -/
namespace ShrincsGolfCandidate.S54
noncomputable section

open OracleComp OracleSpec OracleComp.EvalDist
open Bgs4.Ext2899.R97 (Adv Core St MState emptyCore initSt sampleList ev_const ev_const_mul)
open Bgs4.Ext2899.R97.DetFM (memOf doneSet ev_sum mem_doneSet)
open Bgs4.Ext2899.AdaptivePoissonDom (GTree qb mu)
open Bgs4.Security.WaveD.ShortRAdaptive (bw off)
open Bgs4.Ext2899.EarlyTail (FMHyp)
open DetFM
open scoped ENNReal

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false

def saltRate : ℚ := (1 + 1/2^20) / modulus
def rate : ℝ≥0∞ := ENNReal.ofReal (saltRate : ℝ)

theorem rate_eq : rate = ENNReal.ofReal ((1+1/2^20) / modulus) := by
  unfold rate saltRate
  push_cast
  rfl

theorem rate_le : rate ≤ (1+1/2^19)/2^91 := by
  have h : (1+1/2^20) / (modulus : ℝ) ≤ (1+1/2^19)/2^91 := by norm_num [modulus]
  rw [rate_eq]
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_add (by norm_num) (by positivity),
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]

theorem budget_rate {Q : ℕ} (hQ : Q ≤ 2^127) :
    (Q : ℝ≥0∞) * rate ≤ 2^36 + 2^17 := by
  have h : (Q : ℝ) * ((1+1/2^20) / (modulus : ℝ)) ≤ 2^36 + 2^17 := by
    have hu : (Q : ℝ) ≤ 2^127 := by exact_mod_cast hQ
    refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (1+1/2^20) / (modulus : ℝ))).trans ?_
    norm_num [modulus]
  rw [rate_eq]
  have e := ENNReal.ofReal_le_ofReal h
  rwa [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat] at e

variable {Msg D : Type} [DecidableEq Msg] [Fintype Msg]

abbrev Params (D : Type) := Prm Salt D Seed

def DetFMHyp (P : Params D) (adv : Adv Salt Msg D) (Q L : ℕ) (q : ℝ≥0∞) : Prop :=
  FMHyp (detGame P adv Q L) (fun c => c.early.length) Q q

theorem output_eq (H : ℕ) (z : Stride.Sample modulus) :
    sigOut lineG H z = Stride.output H z := by
  have e : lineG z.2 = fun i => z.2.1 + off z.2.2.val i := by
    funext i
    simp [lineG, off, nsmul_eq_mul]
  unfold sigOut first Stride.output Bgs4.Security.WaveD.ShortR.firstAccepted
  rw [e]

private theorem hit_eq : (hit : Finset Salt → _) = Stride.hit := by
  funext S o
  cases o <;> rfl

theorem count_eq (H : ℕ) (ξ : Msg → Stride.Sample modulus) (t : GTree Msg Salt Bool) :
    ∀ S B, KC lineG H t S B ξ = Stride.count H ξ t S B := by
  induction t with
  | leaf =>
    intro S B
    rw [KC, Stride.count]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [output_eq]
    rw [hit_eq]
  | query m x k ih =>
    intro S B
    rw [KC, Stride.count, ih]
  | sign m k ih =>
    intro S B
    rw [KC, Stride.count, ih, output_eq]
    rw [hit_eq]

def ghost : Seed := (0, 1)

theorem detGame_ev_eq (P : Params D) (hline : P.line = lineG)
    (adv : Adv Salt Msg D) (Q L : ℕ) (F : ℕ → ℝ≥0∞) :
    expectedValue (detGame P adv Q L) (fun c => F c.early.length) =
      expectedValue (sampleList P.dist Q) (fun ρ => ∑ ξ,
        wAll P emptyCore (fun _ => ghost) ξ *
        F (Stride.count P.T ξ (toG (Finset.univ : Finset Msg).toList adv Q L
          (fun _ => none) ρ) (fun _ => ∅) ∅)) := by
  have hall : ∀ m : Msg, m ∈ (Finset.univ : Finset Msg).toList :=
    fun m => Finset.mem_toList.mpr (Finset.mem_univ m)
  have h := main_rep F P lineG _ hall hline adv Q L emptyCore
    (fun _ => ghost) Q (lzInv_empty _ _ _) le_rfl
  unfold detGame
  rw [expectedValue_bind]
  simp only [expectedValue_pure]
  rw [show (initSt [] [] : St Salt Msg D) = ⟨emptyCore, [], []⟩ from rfl, h]
  have hmem : memOf (emptyCore : Core Salt Msg D) = fun _ => none := by
    funext z; simp [memOf, emptyCore, MState.hon]
  have hdone : doneSet (emptyCore : Core Salt Msg D) = ∅ := by
    ext m; simp [mem_doneSet, emptyCore, MState.isDone]
  unfold Psi
  simp_rw [← ev_const_mul]
  rw [← ev_sum, hmem, hdone]
  simp only [show (emptyCore : Core Salt Msg D).early.length = 0 from rfl,
    Nat.zero_add, count_eq]

private theorem bit_nn (P : Params D) (b : Bool) : 0 ≤ bw P.accProb.toReal b := by
  have h := ENNReal.toReal_mono ENNReal.one_ne_top (accProb_le_one P)
  rw [ENNReal.toReal_one] at h
  cases b <;> simp [bw, h]

private theorem bit_eq (P : Params D) (b : Bool) :
    wNu P.accProb b = ENNReal.ofReal (bw P.accProb.toReal b) := by
  have ht := ne_top_of_le_ne_top ENNReal.one_ne_top (accProb_le_one P)
  cases b <;> simp [wNu, bw, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ht]

private theorem law_nn (P : Params D) (A : Salt → Bool) : 0 ≤ Stride.law P.accProb.toReal A :=
  by unfold Stride.law mu; exact Finset.prod_nonneg fun _ _ => bit_nn P _

theorem wAll_empty_eq (P : Params D) (hr : P.r0Dist = r0Dist)
    (ξ : Msg → Stride.Sample modulus) :
    wAll P emptyCore (fun _ => ghost) ξ =
      ENNReal.ofReal (∏ m, Stride.law P.accProb.toReal (ξ m).1 * mass (ξ m).2) := by
  have hw (m : Msg) : 0 ≤ Stride.law P.accProb.toReal (ξ m).1 * mass (ξ m).2 :=
    mul_nonneg (law_nn P _) ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_prod_of_nonneg (fun m _ => hw m)]
  refine Finset.prod_congr rfl fun m _ => ?_
  unfold wMsg
  rw [if_pos (show ((emptyCore : Core Salt Msg D).mst m).isU = true from rfl), hr,
    ENNReal.ofReal_mul (law_nn P _), mass, ENNReal.ofReal_toReal probOutput_ne_top, mul_comm]
  unfold Stride.law mu
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => bit_nn P _)]
  simp_rw [bit_eq P]

theorem perStream_le (P : Params D) (hr : P.r0Dist = r0Dist)
    (hT : P.T ≤ 2^26) (ha : P.accProb.toReal ≤ 1/2^16)
    (t : GTree Msg Salt Bool) (Q : ℕ) (hQ : Q ≤ 2^127) (hq : qb t ≤ Q) (j : ℕ) :
    ∑ ξ, wAll P emptyCore (fun _ => ghost) ξ *
        ((Stride.count P.T ξ t (fun _ => ∅) ∅).choose j : ℝ≥0∞) ≤
      (Q.choose j : ℝ≥0∞) * rate ^ j := by
  have h := Stride.strideFM mass P.accProb.toReal P.T t Q (by decide) (by decide)
    hT ENNReal.toReal_nonneg ha (fun _ => ENNReal.toReal_nonneg) mass_sum atom hq hQ j
  have hw (ξ : Msg → Stride.Sample modulus) :
      0 ≤ ∏ m, Stride.law P.accProb.toReal (ξ m).1 * mass (ξ m).2 :=
    Finset.prod_nonneg fun _ _ => mul_nonneg (law_nn P _) ENNReal.toReal_nonneg
  have he := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_sum_of_nonneg (fun ξ _ => mul_nonneg (hw ξ) (Nat.cast_nonneg _)),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by positivity), ← rate_eq] at he
  refine le_trans (le_of_eq ?_) he
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [wAll_empty_eq P hr, ENNReal.ofReal_mul (hw ξ), ENNReal.ofReal_natCast]

/-- The secret-step factorial moment bound also covers zero acceptance. -/
theorem detFMHyp_stride (P : Params D) (hline : P.line = lineG) (hr : P.r0Dist = r0Dist)
    (hT : P.T ≤ 2^26) (ha : P.accProb.toReal ≤ 1/2^16)
    (adv : Adv Salt Msg D) (Q L : ℕ) (hQ : Q ≤ 2^127) :
    DetFMHyp P adv Q L rate ∧ rate ≠ ⊤ ∧ rate ≤ (1+1/2^19)/2^91 ∧
      (Q : ℝ≥0∞) * rate ≤ 2^36 + 2^17 := by
  refine ⟨?_, ENNReal.ofReal_ne_top, rate_le, budget_rate hQ⟩
  intro j
  rw [detGame_ev_eq P hline adv Q L (fun k => (k.choose j : ℝ≥0∞))]
  refine le_trans ?_ (ev_const (sampleList P.dist Q) _).le
  apply expectedValue_mono
  intro ρ
  exact perStream_le P hr hT ha _ Q hQ (qb_toG _ adv Q L _ ρ) j


end
end ShrincsGolfCandidate.S54
