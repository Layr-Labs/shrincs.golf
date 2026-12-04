import ShrincsGolfCandidate.W2.Spec.Thash

/-!
# Wave 2A `H_msg` PoW Grinding and mixed-height FORS (`k = 8`, heights `14×6, 13×2`)

* 64-bit word-aligned `H_msg` digest unpacking (`w0`: 24-bit PoW, `w1`: 43-bit `pos`,
  `w2`: `forsIdx 0..3`, `w3`: `forsIdx 4..7`): zero cross-word bit splits.
* `powGrind`: bounded retry over `0 .. T_POW - 1`.
* `forsTree`, `forsSign`, `forsVerify`: 2-secrets-per-PRF pair-based FORS trees of height `14`,
  trace-invariance of `forsRoot` (`forsSign_fst_eq_pure`), and kernel-fast symbolic functional
  completeness (`forsVerify_honest`).
-/

namespace ShrincsGolfCandidate.W2.Spec
open ShrincsGolf OracleComp

/-! ### `H_msg` digest unpacking & PoW predicate -/

/-- 24-bit PoW field (bits `0..23` of word 0). -/
def powVal (d : BitVec 256) : BitVec 24 := d.extractLsb' 0 24

/-- PoW acceptance predicate: `powVal < 149` (probability `149 / 2^24`). -/
def powGood (d : BitVec 256) : Bool := (powVal d).toNat < POW_THRESH

/-- 44-bit hypertree/FORS position (bits `0..43` of word 1). -/
def hmsgPos (d : BitVec 256) : BitVec 44 := d.extractLsb' 64 44

/-- 14-bit FORS leaf index for tree `t ∈ Fin 8`:
`t < 4` sits in word 2 (`bits 128..183`), `t ≥ 4` sits in word 3 (`bits 192..247`). -/
def hmsgForsIdx (d : BitVec 256) (t : Fin 8) : BitVec 14 :=
  if t.val < 4 then
    d.extractLsb' (128 + 14 * t.val) 14
  else
    d.extractLsb' (192 + 14 * (t.val - 4)) 14

/-! ### `H_msg` bounded-retry PoW grinding -/

def powGrindLoop (msg : Message) (r : Bytes 17) :
    Nat → Nat → OracleComp HashSpec (Option (Bytes 4 × BitVec 256) × Nat)
  | 0, _ => pure (none, 0)
  | rem + 1, ctr => do
      let ctrBv : Bytes 4 := BitVec.ofNat 32 ctr
      let d ← hashHmsg ctrBv msg r
      if powGood d then
        pure (some (ctrBv, d), 1)
      else do
        let (res, n) ← powGrindLoop msg r rem (ctr + 1)
        pure (res, n + 1)

def powGrind (msg : Message) (r : Bytes 17) :
    OracleComp HashSpec (Option (Bytes 4 × BitVec 256) × Nat) :=
  powGrindLoop msg r T_POW 0

theorem eval_powGrindLoop_some (H : Hash) (msg : Message) (r : Bytes 17) :
    ∀ (rem ctr : Nat) (c : Bytes 4) (d : BitVec 256),
      (evalWithAnswerFn H (powGrindLoop msg r rem ctr)).1 = some (c, d) →
      evalWithAnswerFn H (hashHmsg c msg r) = d ∧ powGood d = true
  | 0, _, _, _, h => by simp [powGrindLoop] at h
  | rem + 1, ctr, c, d, h => by
      simp only [powGrindLoop, evalWithAnswerFn_bind] at h
      split_ifs at h with hg
      · simp only [evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, hg⟩
      · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure] at h
        exact eval_powGrindLoop_some H msg r rem (ctr + 1) c d h

theorem eval_powGrindLoop_ctr (H : Hash) (msg : Message) (r : Bytes 17) :
    ∀ (rem ctr : Nat) (c : Bytes 4) (d : BitVec 256),
      (evalWithAnswerFn H (powGrindLoop msg r rem ctr)).1 = some (c, d) →
      ∃ n, n < ctr + rem ∧ c = BitVec.ofNat 32 n
  | 0, _, _, _, h => by simp [powGrindLoop] at h
  | rem + 1, ctr, c, d, h => by
      simp only [powGrindLoop, evalWithAnswerFn_bind] at h
      split_ifs at h with hg
      · simp only [evalWithAnswerFn_pure, Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨ctr, by omega, h.1.symm⟩
      · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure] at h
        obtain ⟨n, hn, hc⟩ := eval_powGrindLoop_ctr H msg r rem (ctr + 1) c d h
        exact ⟨n, by omega, hc⟩

/-- Every accepted PoW counter is in range `< T_POW < 2^26`. -/
theorem eval_powGrind_ctr_lt (H : Hash) (msg : Message) (r : Bytes 17) (c : Bytes 4)
    (d : BitVec 256) (h : (evalWithAnswerFn H (powGrind msg r)).1 = some (c, d)) :
    c.toNat < 2 ^ 26 := by
  obtain ⟨n, hn, rfl⟩ := eval_powGrindLoop_ctr H msg r T_POW 0 c d h
  have hT : T_POW < 2 ^ 26 := t_pow_lt_u26
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

/-! ### FORS signature structures -/

/-- One FORS tree signature of height `h + 1` (`16 + (h+1)*16` bytes). -/
structure ForsTreeSigGen (h : Nat) where
  skVal : Bytes 16
  auth : Fin (h + 1) → Bytes 16

/-- Wave 2 concrete FORS tree signature (`16 + 14 * 16 = 240 B`). -/
abbrev ForsTreeSig := ForsTreeSigGen 13

/-- All 8 FORS tree signatures (`8 * 240 = 1,920 B`). -/
abbrev ForsSigGen (h : Nat) := Fin FORS_K → ForsTreeSigGen h
abbrev ForsSig := ForsSigGen 13

/-! ### Mixed tree heights: trees `0..5` have height `14`, trees `6, 7` have height `13`

`ForsSig` keeps the uniform 14-slot auth container for every tree. For the two short trees the last
slot (`auth ⟨13, _⟩`) is unused: honest signing writes zero there, verification never reads it, and
the wire codec does not carry it. -/

/-- Leaf index used inside FORS tree `t`: the 14-bit digest field itself for the tall trees, and
the field shifted right by one bit for the two short trees. -/
def forsLeafIdx (t : Fin 8) (i : BitVec 14) : Nat := i.toNat / 2 ^ (14 - forsA t)

theorem forsLeafIdx_of_lt {t : Fin 8} (h : t.val < 6) (i : BitVec 14) :
    forsLeafIdx t i = i.toNat := by
  unfold forsLeafIdx
  rw [forsA_of_lt h]
  simp

theorem forsLeafIdx_of_ge {t : Fin 8} (h : ¬ t.val < 6) (i : BitVec 14) :
    forsLeafIdx t i = i.toNat / 2 := by
  unfold forsLeafIdx
  rw [forsA_of_ge h]
  norm_num

theorem forsLeafIdx_lt (t : Fin 8) (i : BitVec 14) :
    forsLeafIdx t i < 2 * 2 ^ forsHm1 t := by
  have hi := i.isLt
  by_cases h : t.val < 6
  · rw [forsLeafIdx_of_lt h, forsHm1_of_lt h]; omega
  · rw [forsLeafIdx_of_ge h, forsHm1_of_ge h]; omega

/-- Embed a height-`h + 1` auth path into the uniform 14-slot container (unused slots are zero). -/
def padAuth {h : Nat} (auth : Fin (h + 1) → Bytes 16) : Fin 14 → Bytes 16 :=
  fun j => if hj : j.val < h + 1 then auth ⟨j.val, hj⟩ else 0#128

/-- Restrict the uniform 14-slot auth container to its first `n` slots. -/
def cutAuth (n : Nat) (hn : n ≤ 14) (auth : Fin 14 → Bytes 16) : Fin n → Bytes 16 :=
  fun j => auth ⟨j.val, by omega⟩

theorem cutAuth_padAuth {h : Nat} (hn : h + 1 ≤ 14) (auth : Fin (h + 1) → Bytes 16) :
    cutAuth (h + 1) hn (padAuth auth) = auth := by
  funext j
  simp only [cutAuth, padAuth, j.isLt, dite_true]

theorem padAuth_of_ge {h : Nat} (auth : Fin (h + 1) → Bytes 16) (j : Fin 14)
    (hj : h + 1 ≤ j.val) : padAuth auth j = 0#128 := by
  simp only [padAuth, show ¬ j.val < h + 1 by omega, dite_false]

theorem padAuth_of_lt {h : Nat} (auth : Fin (h + 1) → Bytes 16) (j : Fin 14)
    (hj : j.val < h + 1) : padAuth auth j = auth ⟨j.val, hj⟩ := by
  simp only [padAuth, hj, dite_true]

theorem forsA_le14 (t : Fin 8) : forsHm1 t + 1 ≤ 14 := by
  have := forsHm1_le t; omega

/-- The auth slots of tree `t` that verification actually reads. -/
def forsAuthCut (t : Fin 8) (auth : Fin 14 → Bytes 16) : Fin (forsHm1 t + 1) → Bytes 16 :=
  cutAuth (forsHm1 t + 1) (forsA_le14 t) auth

/-- A FORS signature is canonical when every unused auth slot is zero. -/
def ForsCanon (f : ForsSig) : Prop :=
  ∀ (t : Fin 8) (j : Fin 14), forsHm1 t + 1 ≤ j.val → (f t).auth j = 0#128

/-! ### FORS paired-PRF tree builder (height `h + 1`, so `h = 13` gives height `14`) -/

/-- Build a FORS subtree of height `h + 1` spanning leaf pairs `startPair .. startPair + 2^h - 1`
(leaves `2 * startPair .. 2 * (startPair + 2^h) - 1`), harvesting `(auth, skVal)` for
`targetLeaf`. -/
def forsTree (pos : BitVec 44) (t : Fin 8) (sk : SecretKey) (targetLeaf : Nat) :
    (h : Nat) → (startPair : Nat) →
    OracleComp HashSpec (Bytes 16 × (Fin (h + 1) → Bytes 16) × Bytes 16)
  | 0, startPair => do
      let (s0, s1) ← hashPrf2Fors pos t startPair sk
      let l0 ← hashForsLeaf pos t (2 * startPair) s0
      let l1 ← hashForsLeaf pos t (2 * startPair + 1) s1
      let parent ← hashForsNode pos t 1 startPair l0 l1
      let inLeft := targetLeaf == 2 * startPair
      let auth : Fin 1 → Bytes 16 := fun _ => if inLeft then l1 else l0
      let skVal := if inLeft then s0 else s1
      pure (parent, auth, skVal)
  | h + 1, startPair => do
      let (leftRoot, leftAuth, leftSk) ← forsTree pos t sk targetLeaf h startPair
      let (rightRoot, rightAuth, rightSk) ← forsTree pos t sk targetLeaf h (startPair + 2 ^ h)
      let parent ← hashForsNode pos t (h + 2) (startPair / 2 ^ (h + 1)) leftRoot rightRoot
      let inLeft := targetLeaf < 2 * (startPair + 2 ^ h)
      let auth : Fin (h + 2) → Bytes 16 := fun j =>
        if hj : j.val < h + 1 then
          (if inLeft then leftAuth else rightAuth) ⟨j.val, hj⟩
        else
          if inLeft then rightRoot else leftRoot
      let skVal := if inLeft then leftSk else rightSk
      pure (parent, auth, skVal)

/-- Pure root-only FORS subtree (independent of `targetLeaf`), for trace-invariance proofs. -/
def forsTreeRoot (pos : BitVec 44) (t : Fin 8) (sk : SecretKey) :
    (h : Nat) → (startPair : Nat) → OracleComp HashSpec (Bytes 16)
  | 0, startPair => do
      let (s0, s1) ← hashPrf2Fors pos t startPair sk
      let l0 ← hashForsLeaf pos t (2 * startPair) s0
      let l1 ← hashForsLeaf pos t (2 * startPair + 1) s1
      hashForsNode pos t 1 startPair l0 l1
  | h + 1, startPair => do
      let leftRoot ← forsTreeRoot pos t sk h startPair
      let rightRoot ← forsTreeRoot pos t sk h (startPair + 2 ^ h)
      hashForsNode pos t (h + 2) (startPair / 2 ^ (h + 1)) leftRoot rightRoot

private theorem bind_map_fst_f {α β γ : Type} (c : OracleComp HashSpec (α × β))
    (f : α → OracleComp HashSpec γ) :
    (c >>= fun p => f p.1) = (Prod.fst <$> c) >>= f := by
  rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp_def, pure_bind]

theorem forsTree_fst_eq_root (pos : BitVec 44) (t : Fin 8) (sk : SecretKey) (targetLeaf : Nat)
    (h : Nat) :
    ∀ (startPair : Nat),
      Prod.fst <$> forsTree pos t sk targetLeaf h startPair =
        forsTreeRoot pos t sk h startPair := by
  induction h with
  | zero =>
      intro startPair
      simp only [forsTree, forsTreeRoot, map_bind, map_pure, bind_pure]
  | succ h ih =>
      intro startPair
      simp only [forsTree, forsTreeRoot, map_bind, map_pure, bind_pure]
      calc _ = (forsTree pos t sk targetLeaf h startPair >>= fun l =>
            forsTreeRoot pos t sk h (startPair + 2 ^ h) >>= fun r =>
              hashForsNode pos t (h + 2) (startPair / 2 ^ (h + 1)) l.1 r) := by
            refine bind_congr fun l => ?_
            rw [bind_map_fst_f _ (fun r => hashForsNode pos t (h + 2) (startPair / 2 ^ (h + 1)) l.1 r),
              ih (startPair + 2 ^ h)]
        _ = (Prod.fst <$> forsTree pos t sk targetLeaf h startPair) >>= fun l =>
            forsTreeRoot pos t sk h (startPair + 2 ^ h) >>= fun r =>
              hashForsNode pos t (h + 2) (startPair / 2 ^ (h + 1)) l r :=
            bind_map_fst_f _ (fun l => forsTreeRoot pos t sk h (startPair + 2 ^ h) >>= fun r =>
              hashForsNode pos t (h + 2) (startPair / 2 ^ (h + 1)) l r)
        _ = _ := by rw [ih startPair]

/-! ### FORS sign & verify across all 8 trees (parameterized by a symbolic height function `hf`)

Every loop-level definition and lemma is generic in `hf : Fin 8 → Nat` (tree `t` has height
`hf t + 1`), so no proof or `simp` call ever evaluates a concrete tree. Wave 2A instantiates
`hf := forsHm1`. -/

def forsSignTreesGen (hf : Fin 8 → Nat) (pos : BitVec 44) (idxs : Fin 8 → Nat) (sk : SecretKey) :
    (rem idx : Nat) → (Fin 8 → Bytes 16) → ForsSig →
    OracleComp HashSpec ((Fin 8 → Bytes 16) × ForsSig)
  | 0, _, roots, sigs => pure (roots, sigs)
  | rem + 1, idx, roots, sigs =>
      if h8 : idx < 8 then do
        let t : Fin 8 := ⟨idx, h8⟩
        let (root, auth, skVal) ← forsTree pos t sk (idxs t) (hf t) 0
        let roots' : Fin 8 → Bytes 16 := fun j => if j.val == idx then root else roots j
        let sigs' : ForsSig := fun j => if j.val == idx then ⟨skVal, padAuth auth⟩ else sigs j
        forsSignTreesGen hf pos idxs sk rem (idx + 1) roots' sigs'
      else
        forsSignTreesGen hf pos idxs sk rem (idx + 1) roots sigs

/-- Pure root-only FORS tree loop across `rem` trees (independent of `idxs`). -/
def forsSignRootsPureGen (hf : Fin 8 → Nat) (pos : BitVec 44) (sk : SecretKey) :
    (rem idx : Nat) → (Fin 8 → Bytes 16) → OracleComp HashSpec (Fin 8 → Bytes 16)
  | 0, _, roots => pure roots
  | rem + 1, idx, roots =>
      if h8 : idx < 8 then do
        let t : Fin 8 := ⟨idx, h8⟩
        let root ← forsTreeRoot pos t sk (hf t) 0
        let roots' : Fin 8 → Bytes 16 := fun j => if j.val == idx then root else roots j
        forsSignRootsPureGen hf pos sk rem (idx + 1) roots'
      else
        forsSignRootsPureGen hf pos sk rem (idx + 1) roots

theorem forsSignTreesGen_fst_eq_pure (hf : Fin 8 → Nat) (pos : BitVec 44) (idxs : Fin 8 → Nat)
    (sk : SecretKey) (rem : Nat) :
    ∀ (idx : Nat) (roots : Fin 8 → Bytes 16) (sigs : ForsSig),
      Prod.fst <$> forsSignTreesGen hf pos idxs sk rem idx roots sigs =
        forsSignRootsPureGen hf pos sk rem idx roots := by
  induction rem with
  | zero => intro _ _ _; simp [forsSignTreesGen, forsSignRootsPureGen]
  | succ rem ih =>
      intro idx roots sigs
      simp only [forsSignTreesGen, forsSignRootsPureGen]
      split_ifs with h8
      · simp only [map_bind]
        calc _ = (forsTree pos ⟨idx, h8⟩ sk (idxs ⟨idx, h8⟩) (hf ⟨idx, h8⟩) 0 >>= fun res =>
              forsSignRootsPureGen hf pos sk rem (idx + 1)
                (fun j => if j.val == idx then res.1 else roots j)) :=
              bind_congr fun res => ih (idx + 1) _ _
          _ = (Prod.fst <$> forsTree pos ⟨idx, h8⟩ sk (idxs ⟨idx, h8⟩) (hf ⟨idx, h8⟩) 0) >>=
              fun root =>
              forsSignRootsPureGen hf pos sk rem (idx + 1)
                (fun j => if j.val == idx then root else roots j) :=
              bind_map_fst_f _ (fun root => forsSignRootsPureGen hf pos sk rem (idx + 1)
                (fun j => if j.val == idx then root else roots j))
          _ = _ := by rw [forsTree_fst_eq_root]
      · exact ih (idx + 1) roots sigs

def forsSignGen (hf : Fin 8 → Nat) (pos : BitVec 44) (idxs : Fin 8 → Nat) (sk : SecretKey) :
    OracleComp HashSpec (Bytes 16 × ForsSig) := do
  let (roots, sigs) ← forsSignTreesGen hf pos idxs sk FORS_K 0
    (fun _ => 0#128) (fun _ => ⟨0#128, fun _ => 0#128⟩)
  let forsRoot ← hashForsRoots pos roots
  pure (forsRoot, sigs)

def forsRootPureGen (hf : Fin 8 → Nat) (pos : BitVec 44) (sk : SecretKey) :
    OracleComp HashSpec (Bytes 16) := do
  let roots ← forsSignRootsPureGen hf pos sk FORS_K 0 (fun _ => 0#128)
  hashForsRoots pos roots

/-- Leaf indices of all 8 trees for a digest index vector. -/
def forsLeafIdxs (idxs : Fin 8 → BitVec 14) : Fin 8 → Nat := fun t => forsLeafIdx t (idxs t)

/-- FORS signing (`286,715` compressions): builds six trees of height `14` and two of height `13`,
harvests `ForsSig`, and compresses the 8 tree roots into `forsRoot`. -/
def forsSign (pos : BitVec 44) (idxs : Fin 8 → BitVec 14) (sk : SecretKey) :
    OracleComp HashSpec (Bytes 16 × ForsSig) :=
  forsSignGen forsHm1 pos (forsLeafIdxs idxs) sk

/-- Pure `forsRoot` computation depending only on `(pos, sk)` (and NOT on `idxs` or `msg`). -/
def forsRootPure (pos : BitVec 44) (sk : SecretKey) : OracleComp HashSpec (Bytes 16) :=
  forsRootPureGen forsHm1 pos sk

theorem forsSign_def (pos : BitVec 44) (idxs : Fin 8 → BitVec 14) (sk : SecretKey) :
    forsSign pos idxs sk = forsSignGen forsHm1 pos (forsLeafIdxs idxs) sk := rfl

theorem forsRootPure_def (pos : BitVec 44) (sk : SecretKey) :
    forsRootPure pos sk = forsRootPureGen forsHm1 pos sk := rfl

theorem forsSignGen_fst_eq_pure (hf : Fin 8 → Nat) (pos : BitVec 44) (idxs : Fin 8 → Nat)
    (sk : SecretKey) :
    Prod.fst <$> forsSignGen hf pos idxs sk = forsRootPureGen hf pos sk := by
  simp only [forsSignGen, forsRootPureGen, map_bind, map_pure, bind_pure]
  rw [bind_map_fst_f _ (hashForsRoots pos), forsSignTreesGen_fst_eq_pure]

theorem forsSign_fst_eq_pure (pos : BitVec 44) (idxs : Fin 8 → BitVec 14) (sk : SecretKey) :
    Prod.fst <$> forsSign pos idxs sk = forsRootPure pos sk := by
  rw [forsSign_def, forsRootPure_def]
  exact forsSignGen_fst_eq_pure forsHm1 pos (forsLeafIdxs idxs) sk

/-- Bottom-to-top FORS auth-path climb. -/
def forsClimbAux (pos : BitVec 44) (t : Fin 8) :
    (rem : Nat) → (height idx : Nat) → Bytes 16 → (Fin rem → Bytes 16) →
    OracleComp HashSpec (Bytes 16)
  | 0, _, _, node, _ => pure node
  | rem + 1, height, idx, node, auth => do
      let sib := auth ⟨0, Nat.succ_pos rem⟩
      let parent ←
        if idx % 2 == 0 then
          hashForsNode pos t height (idx / 2) node sib
        else
          hashForsNode pos t height (idx / 2) sib node
      forsClimbAux pos t rem (height + 1) (idx / 2) parent (fun j => auth j.succ)

def forsClimb (pos : BitVec 44) (t : Fin 8) (h leafIdx : Nat) (leaf : Bytes 16)
    (auth : Fin h → Bytes 16) : OracleComp HashSpec (Bytes 16) :=
  forsClimbAux pos t h 1 leafIdx leaf auth

def forsVerifyTreesGen (hf : Fin 8 → Nat) (hle : ∀ t, hf t + 1 ≤ 14) (pos : BitVec 44)
    (idxs : Fin 8 → Nat) (sig : ForsSig) :
    (rem idx : Nat) → (Fin 8 → Bytes 16) → OracleComp HashSpec (Fin 8 → Bytes 16)
  | 0, _, acc => pure acc
  | rem + 1, idx, acc =>
      if h8 : idx < 8 then do
        let t : Fin 8 := ⟨idx, h8⟩
        let leafIdx := idxs t
        let leaf ← hashForsLeaf pos t leafIdx (sig t).skVal
        let root ← forsClimb pos t (hf t + 1) leafIdx leaf (cutAuth (hf t + 1) (hle t) (sig t).auth)
        let acc' : Fin 8 → Bytes 16 := fun j => if j.val == idx then root else acc j
        forsVerifyTreesGen hf hle pos idxs sig rem (idx + 1) acc'
      else
        forsVerifyTreesGen hf hle pos idxs sig rem (idx + 1) acc

def forsVerifyGen (hf : Fin 8 → Nat) (hle : ∀ t, hf t + 1 ≤ 14) (pos : BitVec 44)
    (idxs : Fin 8 → Nat) (sig : ForsSig) : OracleComp HashSpec (Bytes 16) := do
  let roots ← forsVerifyTreesGen hf hle pos idxs sig FORS_K 0 (fun _ => 0#128)
  hashForsRoots pos roots

/-- FORS verification (`121` compressions): recovers each of the 8 tree roots (six climbs of `14`
levels, two of `13`) and compresses them. -/
def forsVerify (pos : BitVec 44) (idxs : Fin 8 → BitVec 14) (sig : ForsSig) :
    OracleComp HashSpec (Bytes 16) :=
  forsVerifyGen forsHm1 forsA_le14 pos (forsLeafIdxs idxs) sig

theorem forsVerify_def (pos : BitVec 44) (idxs : Fin 8 → BitVec 14) (sig : ForsSig) :
    forsVerify pos idxs sig = forsVerifyGen forsHm1 forsA_le14 pos (forsLeafIdxs idxs) sig := rfl

/-! ### FORS functional completeness (proved symbolically in `h` — zero tree unfolding!) -/

theorem forsClimbAux_snoc (pos : BitVec 44) (t : Fin 8) (h : Nat) :
    ∀ (height idx : Nat) (leaf : Bytes 16) (auth : Fin (h + 1) → Bytes 16),
      forsClimbAux pos t (h + 1) height idx leaf auth =
        (forsClimbAux pos t h height idx leaf (fun j => auth j.castSucc) >>= fun sub =>
          if (idx / 2 ^ h) % 2 == 0 then
            hashForsNode pos t (height + h) (idx / 2 ^ h / 2) sub (auth ⟨h, Nat.lt_succ_self h⟩)
          else
            hashForsNode pos t (height + h) (idx / 2 ^ h / 2) (auth ⟨h, Nat.lt_succ_self h⟩) sub) := by
  induction h with
  | zero =>
      intro height idx leaf auth
      simp only [forsClimbAux, Nat.pow_zero, Nat.div_one, Nat.add_zero, pure_bind, bind_pure]
  | succ h ih =>
      intro height idx leaf auth
      conv_lhs => rw [forsClimbAux]
      conv_rhs => arg 1; rw [forsClimbAux]
      have h1 : height + 1 + h = height + (h + 1) := by omega
      have h2 : idx / 2 / 2 ^ h = idx / 2 ^ (h + 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
      by_cases hbit : (idx % 2 == 0) = true
      · simp only [hbit, ite_true, bind_assoc]
        refine bind_congr fun parent => ?_
        rw [ih (height + 1) (idx / 2) parent (fun j => auth j.succ), h1, h2]
        rfl
      · simp only [if_neg hbit, bind_assoc]
        refine bind_congr fun parent => ?_
        rw [ih (height + 1) (idx / 2) parent (fun j => auth j.succ), h1, h2]
        rfl

theorem forsTree_climb_honest (H : Hash) (pos : BitVec 44) (t : Fin 8) (sk : SecretKey)
    (targetLeaf : Nat) (h : Nat) :
    ∀ (k : Nat),
      2 * (k * 2 ^ h) ≤ targetLeaf → targetLeaf < 2 * (k * 2 ^ h + 2 ^ h) →
      let res := evalWithAnswerFn H (forsTree pos t sk targetLeaf h (k * 2 ^ h))
      let leaf := evalWithAnswerFn H (hashForsLeaf pos t targetLeaf res.2.2)
      evalWithAnswerFn H (forsClimb pos t (h + 1) targetLeaf leaf res.2.1) = res.1 := by
  induction h with
  | zero =>
      intro k hge hlt
      dsimp only
      simp only [Nat.pow_zero, Nat.mul_one] at hge hlt ⊢
      simp only [forsTree, evalWithAnswerFn_bind, evalWithAnswerFn_pure, forsClimb, forsClimbAux]
      set s := evalWithAnswerFn H (hashPrf2Fors pos t k sk)
      by_cases h0 : targetLeaf = 2 * k
      · subst h0
        have hdiv : 2 * k / 2 = k := by omega
        have hmod : (2 * k % 2 == 0) = true := by simp
        simp only [beq_self_eq_true, ite_true, hmod, hdiv, bind_pure]
      · have h1 : targetLeaf = 2 * k + 1 := by omega
        subst h1
        have hdiv : (2 * k + 1) / 2 = k := by omega
        have hmod : ((2 * k + 1) % 2 == 0) = false := beq_false_of_ne (by omega)
        have hne : (2 * k + 1 == 2 * k) = false := beq_false_of_ne (by omega)
        simp only [hne, Bool.false_eq_true, ite_false, hmod, hdiv, bind_pure]
  | succ h ih =>
      intro k hge hlt
      dsimp only
      have hpow : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [Nat.pow_succ]; omega
      have hkL : k * 2 ^ (h + 1) = (2 * k) * 2 ^ h := by rw [Nat.pow_succ]; ring
      have hkR : k * 2 ^ (h + 1) + 2 ^ h = (2 * k + 1) * 2 ^ h := by rw [Nat.pow_succ]; ring
      have hkR2 : (2 * k + 1) * 2 ^ h + 2 ^ h = k * 2 ^ (h + 1) + 2 ^ (h + 1) := by
        rw [Nat.pow_succ]; ring
      simp only [forsTree, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      set L := evalWithAnswerFn H (forsTree pos t sk targetLeaf h (k * 2 ^ (h + 1)))
      set R := evalWithAnswerFn H (forsTree pos t sk targetLeaf h (k * 2 ^ (h + 1) + 2 ^ h))
      have hdiv_top : k * 2 ^ (h + 1) / 2 ^ (h + 1) = k :=
        Nat.mul_div_cancel k (Nat.pos_of_ne_zero (by positivity))
      have hcur_div : targetLeaf / 2 ^ (h + 2) = k := by
        apply Nat.div_eq_of_lt_le
        · rw [Nat.pow_succ, Nat.mul_comm (2 ^ (h + 1)) 2, ← Nat.mul_assoc]; nlinarith
        · rw [Nat.pow_succ, Nat.succ_mul]; nlinarith
      have hq2 : targetLeaf / 2 ^ (h + 1) / 2 = k := by
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]; exact hcur_div
      rw [forsClimb, forsClimbAux_snoc, evalWithAnswerFn_bind]
      by_cases hLeft : targetLeaf < 2 * (k * 2 ^ (h + 1) + 2 ^ h)
      · have ihL := ih (2 * k) (by omega) (by omega)
        simp only [← hkL] at ihL
        have hbit : (targetLeaf / 2 ^ (h + 1)) % 2 = 0 := by
          have hq : targetLeaf / 2 ^ (h + 1) = 2 * k := by
            apply Nat.div_eq_of_lt_le
            · nlinarith
            · rw [Nat.succ_mul]; nlinarith
          rw [hq]; omega
        have hauth_sub : (fun j : Fin (h + 1) =>
            if hj : j.castSucc.val < h + 1 then
              (if targetLeaf < 2 * (k * 2 ^ (h + 1) + 2 ^ h) then L.2.1 else R.2.1) ⟨j.castSucc.val, hj⟩
            else if targetLeaf < 2 * (k * 2 ^ (h + 1) + 2 ^ h) then R.1 else L.1) = L.2.1 := by
          funext j; simp [j.isLt, hLeft]
        have htop : (if hj : (⟨h + 1, Nat.lt_succ_self (h + 1)⟩ : Fin (h + 2)).val < h + 1 then
            (if targetLeaf < 2 * (k * 2 ^ (h + 1) + 2 ^ h) then L.2.1 else R.2.1) ⟨h + 1, hj⟩
          else if targetLeaf < 2 * (k * 2 ^ (h + 1) + 2 ^ h) then R.1 else L.1) = R.1 := by
          simp [hLeft]
        rw [hauth_sub, if_pos hLeft]
        have ihL' : evalWithAnswerFn H (forsClimbAux pos t (h + 1) 1 targetLeaf
            (evalWithAnswerFn H (hashForsLeaf pos t targetLeaf L.2.2)) L.2.1) = L.1 := ihL
        rw [ihL', htop, hbit, hq2, hdiv_top, show 1 + (h + 1) = h + 2 by omega]
        simp only [beq_self_eq_true, ite_true]
      · have ihR := ih (2 * k + 1) (by omega) (by omega)
        simp only [← hkR] at ihR
        have hbit : (targetLeaf / 2 ^ (h + 1)) % 2 = 1 := by
          have hq : targetLeaf / 2 ^ (h + 1) = 2 * k + 1 := by
            apply Nat.div_eq_of_lt_le
            · nlinarith
            · rw [Nat.succ_mul]; nlinarith
          rw [hq]; omega
        have hauth_sub : (fun j : Fin (h + 1) =>
            if hj : j.castSucc.val < h + 1 then
              (if targetLeaf < 2 * (k * 2 ^ (h + 1) + 2 ^ h) then L.2.1 else R.2.1) ⟨j.castSucc.val, hj⟩
            else if targetLeaf < 2 * (k * 2 ^ (h + 1) + 2 ^ h) then R.1 else L.1) = R.2.1 := by
          funext j; simp [j.isLt, hLeft]
        have htop : (if hj : (⟨h + 1, Nat.lt_succ_self (h + 1)⟩ : Fin (h + 2)).val < h + 1 then
            (if targetLeaf < 2 * (k * 2 ^ (h + 1) + 2 ^ h) then L.2.1 else R.2.1) ⟨h + 1, hj⟩
          else if targetLeaf < 2 * (k * 2 ^ (h + 1) + 2 ^ h) then R.1 else L.1) = L.1 := by
          simp [hLeft]
        rw [hauth_sub, if_neg hLeft]
        have ihR' : evalWithAnswerFn H (forsClimbAux pos t (h + 1) 1 targetLeaf
            (evalWithAnswerFn H (hashForsLeaf pos t targetLeaf R.2.2)) R.2.1) = R.1 := ihR
        rw [ihR', htop, hbit, hq2, hdiv_top, show 1 + (h + 1) = h + 2 by omega]
        have hne : ((1 : Nat) == 0) = false := rfl
        rw [hne]
        simp only [Bool.false_eq_true, ite_false]

/-- Corollary at `startPair = 0` without unfolding `forsTree`. -/
theorem forsTree_climb_honest_zero (H : Hash) (pos : BitVec 44) (t : Fin 8) (sk : SecretKey)
    (targetLeaf : Nat) (h : Nat) (hlt : targetLeaf < 2 * 2 ^ h) :
    let res := evalWithAnswerFn H (forsTree pos t sk targetLeaf h 0)
    let leaf := evalWithAnswerFn H (hashForsLeaf pos t targetLeaf res.2.2)
    evalWithAnswerFn H (forsClimb pos t (h + 1) targetLeaf leaf res.2.1) = res.1 := by
  have h0 := forsTree_climb_honest H pos t sk targetLeaf h 0
    (by simp) (by simpa using hlt)
  rw [Nat.zero_mul] at h0
  exact h0

theorem eval_forsSignTreesGen_spec (hf : Fin 8 → Nat) (H : Hash) (pos : BitVec 44)
    (idxs : Fin 8 → Nat) (sk : SecretKey) :
    ∀ (rem idx : Nat) (roots : Fin 8 → Bytes 16) (sigs : ForsSig) (j : Fin 8),
      (j.val < idx →
        (evalWithAnswerFn H (forsSignTreesGen hf pos idxs sk rem idx roots sigs)).1 j = roots j ∧
        (evalWithAnswerFn H (forsSignTreesGen hf pos idxs sk rem idx roots sigs)).2 j = sigs j) ∧
      (idx ≤ j.val → j.val < idx + rem →
        (evalWithAnswerFn H (forsSignTreesGen hf pos idxs sk rem idx roots sigs)).1 j =
          (evalWithAnswerFn H (forsTree pos j sk (idxs j) (hf j) 0)).1 ∧
        (evalWithAnswerFn H (forsSignTreesGen hf pos idxs sk rem idx roots sigs)).2 j =
          ⟨(evalWithAnswerFn H (forsTree pos j sk (idxs j) (hf j) 0)).2.2,
            padAuth (evalWithAnswerFn H (forsTree pos j sk (idxs j) (hf j) 0)).2.1⟩)
  | 0, idx, roots, sigs, j => by
      constructor
      · intro _; simp [forsSignTreesGen]
      · intro h1 h2; omega
  | rem + 1, idx, roots, sigs, j => by
      have ih := eval_forsSignTreesGen_spec hf H pos idxs sk rem (idx + 1)
      simp only [forsSignTreesGen]
      by_cases h8 : idx < 8
      · simp only [h8, dite_true, evalWithAnswerFn_bind]
        constructor
        · intro hj
          rw [((ih _ _ j).1 (by omega)).1, ((ih _ _ j).1 (by omega)).2]
          have hne : (j.val == idx) = false := beq_false_of_ne (by omega)
          simp only [hne, Bool.false_eq_true, ite_false, and_self]
        · intro hge hlt
          by_cases hjeq : j.val = idx
          · rw [((ih _ _ j).1 (by omega)).1, ((ih _ _ j).1 (by omega)).2]
            subst hjeq
            constructor
            · simp only [beq_self_eq_true, ite_true]
            · simp only [beq_self_eq_true, ite_true]
          · exact (ih _ _ j).2 (by omega) (by omega)
      · simp only [h8, dite_false]
        constructor
        · intro hj; exact (ih roots sigs j).1 (by omega)
        · intro hge hlt; have := j.isLt; omega

theorem eval_forsVerifyTreesGen_spec (hf : Fin 8 → Nat) (hle : ∀ t, hf t + 1 ≤ 14) (H : Hash)
    (pos : BitVec 44) (idxs : Fin 8 → Nat) (sig : ForsSig) :
    ∀ (rem idx : Nat) (acc : Fin 8 → Bytes 16) (j : Fin 8),
      (j.val < idx →
        evalWithAnswerFn H (forsVerifyTreesGen hf hle pos idxs sig rem idx acc) j = acc j) ∧
      (idx ≤ j.val → j.val < idx + rem →
        evalWithAnswerFn H (forsVerifyTreesGen hf hle pos idxs sig rem idx acc) j =
          evalWithAnswerFn H (forsClimb pos j (hf j + 1) (idxs j)
            (evalWithAnswerFn H (hashForsLeaf pos j (idxs j) (sig j).skVal))
            (cutAuth (hf j + 1) (hle j) (sig j).auth)))
  | 0, idx, acc, j => by
      constructor
      · intro _; simp [forsVerifyTreesGen]
      · intro h1 h2; omega
  | rem + 1, idx, acc, j => by
      have ih := eval_forsVerifyTreesGen_spec hf hle H pos idxs sig rem (idx + 1)
      simp only [forsVerifyTreesGen]
      by_cases h8 : idx < 8
      · simp only [h8, dite_true, evalWithAnswerFn_bind]
        constructor
        · intro hj
          rw [(ih _ j).1 (by omega)]
          have hne : (j.val == idx) = false := beq_false_of_ne (by omega)
          simp only [hne, Bool.false_eq_true, ite_false]
        · intro hge hlt
          by_cases hjeq : j.val = idx
          · rw [(ih _ j).1 (by omega)]
            subst hjeq
            simp only [beq_self_eq_true, ite_true]
          · exact (ih _ j).2 (by omega) (by omega)
      · simp only [h8, dite_false]
        constructor
        · intro hj; exact (ih acc j).1 (by omega)
        · intro hge hlt; have := j.isLt; omega

/-- The signature half of `forsSignGen` is the signature half of the tree loop. -/
theorem eval_forsSignGen_snd (hf : Fin 8 → Nat) (H : Hash) (pos : BitVec 44)
    (idxs : Fin 8 → Nat) (sk : SecretKey) :
    (evalWithAnswerFn H (forsSignGen hf pos idxs sk)).2 =
      (evalWithAnswerFn H (forsSignTreesGen hf pos idxs sk FORS_K 0
        (fun _ => 0#128) (fun _ => ⟨0#128, fun _ => 0#128⟩))).2 := by
  simp only [forsSignGen, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

/-- Per-tree characterisation of the honest FORS signature (generic heights). -/
theorem eval_forsSignGen_tree (hf : Fin 8 → Nat) (H : Hash) (pos : BitVec 44)
    (idxs : Fin 8 → Nat) (sk : SecretKey) (j : Fin 8) :
    (evalWithAnswerFn H (forsSignGen hf pos idxs sk)).2 j =
      ⟨(evalWithAnswerFn H (forsTree pos j sk (idxs j) (hf j) 0)).2.2,
        padAuth (evalWithAnswerFn H (forsTree pos j sk (idxs j) (hf j) 0)).2.1⟩ := by
  rw [eval_forsSignGen_snd]
  have hj : j.val < 0 + FORS_K := by have := j.isLt; unfold FORS_K; omega
  exact ((eval_forsSignTreesGen_spec hf H pos idxs sk FORS_K 0 (fun _ => 0#128)
    (fun _ => ⟨0#128, fun _ => 0#128⟩) j).2 (Nat.zero_le _) hj).2

/-- Per-tree characterisation of the honest Wave 2A FORS signature. -/
theorem eval_forsSign_tree (H : Hash) (pos : BitVec 44) (idxs : Fin 8 → BitVec 14)
    (sk : SecretKey) (j : Fin 8) :
    (evalWithAnswerFn H (forsSign pos idxs sk)).2 j =
      ⟨(evalWithAnswerFn H (forsTree pos j sk (forsLeafIdxs idxs j) (forsHm1 j) 0)).2.2,
        padAuth (evalWithAnswerFn H
          (forsTree pos j sk (forsLeafIdxs idxs j) (forsHm1 j) 0)).2.1⟩ := by
  rw [forsSign_def]
  exact eval_forsSignGen_tree forsHm1 H pos (forsLeafIdxs idxs) sk j

/-- Honest FORS signatures are canonical: the unused auth slot of each short tree is zero. -/
theorem forsSign_canonical (H : Hash) (pos : BitVec 44) (idxs : Fin 8 → BitVec 14)
    (sk : SecretKey) : ForsCanon (evalWithAnswerFn H (forsSign pos idxs sk)).2 := by
  intro t j hj
  rw [eval_forsSign_tree H pos idxs sk t]
  exact padAuth_of_ge _ j hj

/-- Symbolic FORS functional completeness for any height function (zero concrete tree unfolding). -/
theorem forsVerifyGen_honest (hf : Fin 8 → Nat) (hle : ∀ t, hf t + 1 ≤ 14) (H : Hash)
    (pos : BitVec 44) (idxs : Fin 8 → Nat) (sk : SecretKey)
    (hbound : ∀ j : Fin 8, idxs j < 2 * 2 ^ hf j) :
    evalWithAnswerFn H (forsVerifyGen hf hle pos idxs
        (evalWithAnswerFn H (forsSignGen hf pos idxs sk)).2) =
      (evalWithAnswerFn H (forsSignGen hf pos idxs sk)).1 := by
  simp only [forsSignGen, forsVerifyGen, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  apply congrArg (fun roots => evalWithAnswerFn H (hashForsRoots pos roots))
  funext j
  have hj : j.val < 0 + FORS_K := by have := j.isLt; unfold FORS_K; omega
  have hvs := (eval_forsVerifyTreesGen_spec hf hle H pos idxs
    (evalWithAnswerFn H (forsSignTreesGen hf pos idxs sk FORS_K 0 (fun _ => 0#128)
      (fun _ => ⟨0#128, fun _ => 0#128⟩))).2 FORS_K 0 (fun _ => 0#128) j).2
    (Nat.zero_le _) hj
  have hss := (eval_forsSignTreesGen_spec hf H pos idxs sk FORS_K 0 (fun _ => 0#128)
    (fun _ => ⟨0#128, fun _ => 0#128⟩) j).2 (Nat.zero_le _) hj
  rw [hvs, hss.2, hss.1]
  simp only [cutAuth_padAuth]
  exact forsTree_climb_honest_zero H pos j sk (idxs j) (hf j) (hbound j)

/-- **FORS functional completeness:** for any fixed oracle `H`, `forsVerify` recovers the exact
`forsRoot` produced by `forsSign`. -/
theorem forsVerify_honest (H : Hash) (pos : BitVec 44) (idxs : Fin 8 → BitVec 14) (sk : SecretKey) :
    evalWithAnswerFn H (forsVerify pos idxs (evalWithAnswerFn H (forsSign pos idxs sk)).2) =
      (evalWithAnswerFn H (forsSign pos idxs sk)).1 := by
  rw [forsVerify_def, forsSign_def]
  exact forsVerifyGen_honest forsHm1 forsA_le14 H pos (forsLeafIdxs idxs) sk
    (fun j => forsLeafIdx_lt j (idxs j))

/-- Verification only reads the used auth slots: signatures that agree there verify identically. -/
theorem forsVerifyTreesGen_congr (hf : Fin 8 → Nat) (hle : ∀ t, hf t + 1 ≤ 14) (pos : BitVec 44)
    (idxs : Fin 8 → Nat) (f g : ForsSig)
    (hsk : ∀ t : Fin 8, (f t).skVal = (g t).skVal)
    (hauth : ∀ t : Fin 8,
      cutAuth (hf t + 1) (hle t) (f t).auth = cutAuth (hf t + 1) (hle t) (g t).auth) :
    ∀ (rem idx : Nat) (acc : Fin 8 → Bytes 16),
      forsVerifyTreesGen hf hle pos idxs f rem idx acc =
        forsVerifyTreesGen hf hle pos idxs g rem idx acc := by
  intro rem
  induction rem with
  | zero => intro idx acc; simp only [forsVerifyTreesGen]
  | succ rem ih =>
      intro idx acc
      simp only [forsVerifyTreesGen]
      split_ifs with h8
      · rw [hsk ⟨idx, h8⟩, hauth ⟨idx, h8⟩]
        refine bind_congr fun leaf => bind_congr fun root => ?_
        exact ih (idx + 1) _
      · exact ih (idx + 1) acc

theorem forsVerifyGen_congr (hf : Fin 8 → Nat) (hle : ∀ t, hf t + 1 ≤ 14) (pos : BitVec 44)
    (idxs : Fin 8 → Nat) (f g : ForsSig)
    (hsk : ∀ t : Fin 8, (f t).skVal = (g t).skVal)
    (hauth : ∀ t : Fin 8,
      cutAuth (hf t + 1) (hle t) (f t).auth = cutAuth (hf t + 1) (hle t) (g t).auth) :
    forsVerifyGen hf hle pos idxs f = forsVerifyGen hf hle pos idxs g := by
  simp only [forsVerifyGen]
  rw [forsVerifyTreesGen_congr hf hle pos idxs f g hsk hauth]

theorem forsVerify_congr (pos : BitVec 44) (idxs : Fin 8 → BitVec 14) (f g : ForsSig)
    (hsk : ∀ t : Fin 8, (f t).skVal = (g t).skVal)
    (hauth : ∀ t : Fin 8, forsAuthCut t (f t).auth = forsAuthCut t (g t).auth) :
    forsVerify pos idxs f = forsVerify pos idxs g := by
  rw [forsVerify_def, forsVerify_def]
  exact forsVerifyGen_congr forsHm1 forsA_le14 pos (forsLeafIdxs idxs) f g hsk hauth

end ShrincsGolfCandidate.W2.Spec
