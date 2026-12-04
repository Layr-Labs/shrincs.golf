import ShrincsGolfCandidate.W2.Spec.Thash

/-!
# Wave 2 `H_msg` PoW Grinding and FORS (`k = 8`, heights `6 × 14 + 2 × 13`)

* 64-bit word-aligned `H_msg` digest unpacking (`w0`: 24-bit PoW, `w1`: 44-bit `pos`,
  `w2`: `forsIdx 0..3`, `w3`: `forsIdx 4..7`): zero cross-word bit splits.
* `powGrind`: bounded retry over `0 .. T_POW - 1`.
* `forsTree`, `forsSign`, `forsVerify`: 2-secrets-per-PRF pair-based FORS trees; trees `0..5` have
  height `14` (leaf index = the 14-bit field), trees `6, 7` have height `13` (leaf index = the low
  13 bits of the field). Trace-invariance of `forsRoot` (`forsSign_fst_eq_pure`) and symbolic
  functional completeness (`forsVerify_honest`).
-/

namespace ShrincsGolfCandidate.W2.Spec
open ShrincsGolf OracleComp

/-! ### `H_msg` digest unpacking & PoW predicate -/

/-- 24-bit PoW field (bits `0..23` of word 0). -/
def powVal (d : BitVec 256) : BitVec 24 := d.extractLsb' 0 24

/-- PoW acceptance predicate: `powVal < 128` (probability `128 / 2^24`). -/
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

/-! ### FORS sign & verify across all 8 trees (parameterized by symbolic `h`) -/

def forsSignTreesGen (h : Nat) (pos : BitVec 44) (idxs : Fin 8 → Nat) (sk : SecretKey) :
    (rem idx : Nat) → (Fin 8 → Bytes 16) → ForsSigGen h →
    OracleComp HashSpec ((Fin 8 → Bytes 16) × ForsSigGen h)
  | 0, _, roots, sigs => pure (roots, sigs)
  | rem + 1, idx, roots, sigs =>
      if h8 : idx < 8 then do
        let t : Fin 8 := ⟨idx, h8⟩
        let (root, auth, skVal) ← forsTree pos t sk (idxs t) h 0
        let roots' : Fin 8 → Bytes 16 := fun j => if j.val == idx then root else roots j
        let sigs' : ForsSigGen h := fun j => if j.val == idx then ⟨skVal, auth⟩ else sigs j
        forsSignTreesGen h pos idxs sk rem (idx + 1) roots' sigs'
      else
        forsSignTreesGen h pos idxs sk rem (idx + 1) roots sigs

/-- Pure root-only FORS tree loop across `rem` trees (independent of `idxs`). -/
def forsSignRootsPureGen (h : Nat) (pos : BitVec 44) (sk : SecretKey) :
    (rem idx : Nat) → (Fin 8 → Bytes 16) → OracleComp HashSpec (Fin 8 → Bytes 16)
  | 0, _, roots => pure roots
  | rem + 1, idx, roots =>
      if h8 : idx < 8 then do
        let t : Fin 8 := ⟨idx, h8⟩
        let root ← forsTreeRoot pos t sk h 0
        let roots' : Fin 8 → Bytes 16 := fun j => if j.val == idx then root else roots j
        forsSignRootsPureGen h pos sk rem (idx + 1) roots'
      else
        forsSignRootsPureGen h pos sk rem (idx + 1) roots

theorem forsSignTreesGen_fst_eq_pure (h : Nat) (pos : BitVec 44) (idxs : Fin 8 → Nat)
    (sk : SecretKey) (rem : Nat) :
    ∀ (idx : Nat) (roots : Fin 8 → Bytes 16) (sigs : ForsSigGen h),
      Prod.fst <$> forsSignTreesGen h pos idxs sk rem idx roots sigs =
        forsSignRootsPureGen h pos sk rem idx roots := by
  induction rem with
  | zero => intro _ _ _; simp [forsSignTreesGen, forsSignRootsPureGen]
  | succ rem ih =>
      intro idx roots sigs
      simp only [forsSignTreesGen, forsSignRootsPureGen]
      split_ifs with h8
      · simp only [map_bind]
        calc _ = (forsTree pos ⟨idx, h8⟩ sk (idxs ⟨idx, h8⟩) h 0 >>= fun res =>
              forsSignRootsPureGen h pos sk rem (idx + 1)
                (fun j => if j.val == idx then res.1 else roots j)) :=
              bind_congr fun res => ih (idx + 1) _ _
          _ = (Prod.fst <$> forsTree pos ⟨idx, h8⟩ sk (idxs ⟨idx, h8⟩) h 0) >>= fun root =>
              forsSignRootsPureGen h pos sk rem (idx + 1)
                (fun j => if j.val == idx then root else roots j) :=
              bind_map_fst_f _ (fun root => forsSignRootsPureGen h pos sk rem (idx + 1)
                (fun j => if j.val == idx then root else roots j))
          _ = _ := by rw [forsTree_fst_eq_root]
      · exact ih (idx + 1) roots sigs

def forsSignGen (h : Nat) (pos : BitVec 44) (idxs : Fin 8 → Nat) (sk : SecretKey) :
    OracleComp HashSpec (Bytes 16 × ForsSigGen h) := do
  let (roots, sigs) ← forsSignTreesGen h pos idxs sk FORS_K 0
    (fun _ => 0#128) (fun _ => ⟨0#128, fun _ => 0#128⟩)
  let forsRoot ← hashForsRoots pos roots
  pure (forsRoot, sigs)

def forsRootPureGen (h : Nat) (pos : BitVec 44) (sk : SecretKey) :
    OracleComp HashSpec (Bytes 16) := do
  let roots ← forsSignRootsPureGen h pos sk FORS_K 0 (fun _ => 0#128)
  hashForsRoots pos roots

/-- Pad a height-`h + 1` tree signature to height `h + 2` with a zero top auth node. -/
def forsPadTreeSigGen (h : Nat) (s : ForsTreeSigGen h) : ForsTreeSigGen (h + 1) :=
  ⟨s.skVal, fun j => if hj : j.val < h + 1 then s.auth ⟨j.val, hj⟩ else 0#128⟩

/-- Drop the top auth node of a height-`h + 2` tree signature. -/
def forsTruncTreeSigGen (h : Nat) (s : ForsTreeSigGen (h + 1)) : ForsTreeSigGen h :=
  ⟨s.skVal, fun j => s.auth j.castSucc⟩

/-- Merge `a` (trees `t < k`) with the padded `b` (trees `t ≥ k`). -/
def forsMergeSigGen (h k : Nat) (a : ForsSigGen (h + 1)) (b : ForsSigGen h) : ForsSigGen (h + 1) :=
  fun t => if t.val < k then a t else forsPadTreeSigGen h (b t)

theorem forsTruncTreeSigGen_pad (h : Nat) (s : ForsTreeSigGen h) :
    forsTruncTreeSigGen h (forsPadTreeSigGen h s) = s := by
  rcases s with ⟨sk, auth⟩
  simp only [forsTruncTreeSigGen, forsPadTreeSigGen, Fin.coe_castSucc, Fin.is_lt, dite_true]

/-- Pad a height-`13` tree signature (`13` auth nodes) to the common `ForsTreeSig` shape with a
zero 14th auth node (never encoded on the wire, never read by the verifier). -/
abbrev forsPadTreeSig (s : ForsTreeSigGen 12) : ForsTreeSig := forsPadTreeSigGen 12 s

/-- Truncate a tree signature to its first `13` auth nodes (height-`13` view). -/
abbrev forsTruncTreeSig (s : ForsTreeSig) : ForsTreeSigGen 12 := forsTruncTreeSigGen 12 s

/-- Height-`13` view of all 8 tree signatures (only trees `6, 7` are read through it). -/
def forsTruncSig (sig : ForsSig) : ForsSigGen 12 := fun t => forsTruncTreeSig (sig t)

/-- Merge the long-tree signatures (`t < 6`) with the padded short-tree signatures (`t ≥ 6`). -/
abbrev forsMergeSig (a : ForsSigGen 13) (b : ForsSigGen 12) : ForsSig :=
  forsMergeSigGen 12 FORS_K_LONG a b

theorem forsTruncTreeSig_pad (s : ForsTreeSigGen 12) : forsTruncTreeSig (forsPadTreeSig s) = s :=
  forsTruncTreeSigGen_pad 12 s

/-- Leaf indices of the long trees (`t < 6`): the 14-bit fields. -/
abbrev forsIdxLong (idxs : Fin 8 → BitVec 14) : Fin 8 → Nat := fun t => (idxs t).toNat

/-- Leaf indices of the short trees (`t ≥ 6`): the low 13 bits of the 14-bit fields. -/
abbrev forsIdxShort (idxs : Fin 8 → BitVec 14) : Fin 8 → Nat := fun t => (idxs t).toNat % 2 ^ 13

/-- FORS signing (`286,715` compressions): builds trees `0..5` of height `14` and trees `6, 7` of
height `13`, harvests `ForsSig`, and compresses the 8 tree roots into `forsRoot`. -/
def forsSign (pos : BitVec 44) (idxs : Fin 8 → BitVec 14) (sk : SecretKey) :
    OracleComp HashSpec (Bytes 16 × ForsSig) := do
  let res1 ← forsSignTreesGen 13 pos (forsIdxLong idxs) sk FORS_K_LONG 0
    (fun _ => 0#128) (fun _ => ⟨0#128, fun _ => 0#128⟩)
  let res2 ← forsSignTreesGen 12 pos (forsIdxShort idxs) sk FORS_K_SHORT FORS_K_LONG
    res1.1 (fun _ => ⟨0#128, fun _ => 0#128⟩)
  let forsRoot ← hashForsRoots pos res2.1
  pure (forsRoot, forsMergeSig res1.2 res2.2)

/-- Pure `forsRoot` computation depending only on `(pos, sk)` (and NOT on `idxs` or `msg`). -/
def forsRootPure (pos : BitVec 44) (sk : SecretKey) : OracleComp HashSpec (Bytes 16) := do
  let roots1 ← forsSignRootsPureGen 13 pos sk FORS_K_LONG 0 (fun _ => 0#128)
  let roots2 ← forsSignRootsPureGen 12 pos sk FORS_K_SHORT FORS_K_LONG roots1
  hashForsRoots pos roots2

theorem forsSignGen_fst_eq_pure (h : Nat) (pos : BitVec 44) (idxs : Fin 8 → Nat) (sk : SecretKey) :
    Prod.fst <$> forsSignGen h pos idxs sk = forsRootPureGen h pos sk := by
  simp only [forsSignGen, forsRootPureGen, map_bind, map_pure, bind_pure]
  rw [bind_map_fst_f _ (hashForsRoots pos), forsSignTreesGen_fst_eq_pure]

theorem forsSign_fst_eq_pure (pos : BitVec 44) (idxs : Fin 8 → BitVec 14) (sk : SecretKey) :
    Prod.fst <$> forsSign pos idxs sk = forsRootPure pos sk := by
  simp only [forsSign, forsRootPure, map_bind, map_pure, bind_pure]
  have hin : ∀ roots1 : Fin 8 → Bytes 16,
      (forsSignTreesGen 12 pos (forsIdxShort idxs) sk FORS_K_SHORT FORS_K_LONG roots1
          (fun _ => ⟨0#128, fun _ => 0#128⟩) >>= fun y => hashForsRoots pos y.1) =
        forsSignRootsPureGen 12 pos sk FORS_K_SHORT FORS_K_LONG roots1 >>= hashForsRoots pos := by
    intro roots1
    rw [bind_map_fst_f _ (hashForsRoots pos), forsSignTreesGen_fst_eq_pure]
  simp only [hin]
  rw [bind_map_fst_f _ (fun roots1 =>
      forsSignRootsPureGen 12 pos sk FORS_K_SHORT FORS_K_LONG roots1 >>= hashForsRoots pos),
    forsSignTreesGen_fst_eq_pure]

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

def forsVerifyTreesGen (h : Nat) (pos : BitVec 44) (idxs : Fin 8 → Nat) (sig : ForsSigGen h) :
    (rem idx : Nat) → (Fin 8 → Bytes 16) → OracleComp HashSpec (Fin 8 → Bytes 16)
  | 0, _, acc => pure acc
  | rem + 1, idx, acc =>
      if h8 : idx < 8 then do
        let t : Fin 8 := ⟨idx, h8⟩
        let leafIdx := idxs t
        let leaf ← hashForsLeaf pos t leafIdx (sig t).skVal
        let root ← forsClimb pos t (h + 1) leafIdx leaf (sig t).auth
        let acc' : Fin 8 → Bytes 16 := fun j => if j.val == idx then root else acc j
        forsVerifyTreesGen h pos idxs sig rem (idx + 1) acc'
      else
        forsVerifyTreesGen h pos idxs sig rem (idx + 1) acc

def forsVerifyGen (h : Nat) (pos : BitVec 44) (idxs : Fin 8 → Nat) (sig : ForsSigGen h) :
    OracleComp HashSpec (Bytes 16) := do
  let roots ← forsVerifyTreesGen h pos idxs sig FORS_K 0 (fun _ => 0#128)
  hashForsRoots pos roots

/-- FORS verification (`121` compressions): recovers each of the 8 tree roots (trees `0..5` climb
`14` levels, trees `6, 7` climb `13` levels) and compresses them. -/
def forsVerify (pos : BitVec 44) (idxs : Fin 8 → BitVec 14) (sig : ForsSig) :
    OracleComp HashSpec (Bytes 16) := do
  let roots1 ← forsVerifyTreesGen 13 pos (forsIdxLong idxs) sig FORS_K_LONG 0 (fun _ => 0#128)
  let roots2 ← forsVerifyTreesGen 12 pos (forsIdxShort idxs) (forsTruncSig sig) FORS_K_SHORT
    FORS_K_LONG roots1
  hashForsRoots pos roots2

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

/-- `forsTree_climb_honest_zero` stated for any tree signature equal to the harvested one. -/
theorem forsTree_climb_honest_sig (H : Hash) (pos : BitVec 44) (t : Fin 8) (sk : SecretKey)
    (targetLeaf : Nat) (h : Nat) (hlt : targetLeaf < 2 * 2 ^ h) (s : ForsTreeSigGen h)
    (hs : s = ⟨(evalWithAnswerFn H (forsTree pos t sk targetLeaf h 0)).2.2,
      (evalWithAnswerFn H (forsTree pos t sk targetLeaf h 0)).2.1⟩) :
    evalWithAnswerFn H (forsClimb pos t (h + 1) targetLeaf
        (evalWithAnswerFn H (hashForsLeaf pos t targetLeaf s.skVal)) s.auth) =
      (evalWithAnswerFn H (forsTree pos t sk targetLeaf h 0)).1 := by
  subst hs
  exact forsTree_climb_honest_zero H pos t sk targetLeaf h hlt

theorem eval_forsSignTreesGen_spec (h : Nat) (H : Hash) (pos : BitVec 44)
    (idxs : Fin 8 → Nat) (sk : SecretKey) :
    ∀ (rem idx : Nat) (roots : Fin 8 → Bytes 16) (sigs : ForsSigGen h) (j : Fin 8),
      (j.val < idx →
        (evalWithAnswerFn H (forsSignTreesGen h pos idxs sk rem idx roots sigs)).1 j = roots j ∧
        (evalWithAnswerFn H (forsSignTreesGen h pos idxs sk rem idx roots sigs)).2 j = sigs j) ∧
      (idx ≤ j.val → j.val < idx + rem →
        let res := evalWithAnswerFn H (forsTree pos j sk (idxs j) h 0)
        (evalWithAnswerFn H (forsSignTreesGen h pos idxs sk rem idx roots sigs)).1 j = res.1 ∧
        (evalWithAnswerFn H (forsSignTreesGen h pos idxs sk rem idx roots sigs)).2 j = ⟨res.2.2, res.2.1⟩)
  | 0, idx, roots, sigs, j => by
      constructor
      · intro _; simp [forsSignTreesGen]
      · intro h1 h2; omega
  | rem + 1, idx, roots, sigs, j => by
      have ih := eval_forsSignTreesGen_spec h H pos idxs sk rem (idx + 1)
      simp only [forsSignTreesGen]
      by_cases h8 : idx < 8
      · simp only [h8, dite_true, evalWithAnswerFn_bind]
        set t : Fin 8 := ⟨idx, h8⟩
        set res := evalWithAnswerFn H (forsTree pos t sk (idxs t) h 0)
        set roots' : Fin 8 → Bytes 16 := fun k => if k.val == idx then res.1 else roots k
        set sigs' : ForsSigGen h := fun k => if k.val == idx then ⟨res.2.2, res.2.1⟩ else sigs k
        constructor
        · intro hj
          have hkeep := (ih roots' sigs' j).1 (by omega)
          have hne : (j.val == idx) = false := beq_false_of_ne (by omega)
          simp only [roots', sigs', hne, Bool.false_eq_true, ite_false] at hkeep
          exact hkeep
        · intro hge hlt
          by_cases hjeq : j.val = idx
          · have hkeep := (ih roots' sigs' j).1 (by omega)
            have ht : t = j := Fin.ext hjeq.symm
            rw [hkeep.1, hkeep.2]
            simp only [roots', sigs', hjeq, beq_self_eq_true, ite_true, res, ht, and_self]
          · exact (ih roots' sigs' j).2 (by omega) (by omega)
      · simp only [h8, dite_false]
        constructor
        · intro hj; exact (ih roots sigs j).1 (by omega)
        · intro hge hlt; have := j.isLt; omega

theorem eval_forsVerifyTreesGen_spec (h : Nat) (H : Hash) (pos : BitVec 44)
    (idxs : Fin 8 → Nat) (sig : ForsSigGen h) :
    ∀ (rem idx : Nat) (acc : Fin 8 → Bytes 16) (j : Fin 8),
      (j.val < idx →
        evalWithAnswerFn H (forsVerifyTreesGen h pos idxs sig rem idx acc) j = acc j) ∧
      (idx ≤ j.val → j.val < idx + rem →
        let leaf := evalWithAnswerFn H (hashForsLeaf pos j (idxs j) (sig j).skVal)
        evalWithAnswerFn H (forsVerifyTreesGen h pos idxs sig rem idx acc) j =
          evalWithAnswerFn H (forsClimb pos j (h + 1) (idxs j) leaf (sig j).auth))
  | 0, idx, acc, j => by
      constructor
      · intro _; simp [forsVerifyTreesGen]
      · intro h1 h2; omega
  | rem + 1, idx, acc, j => by
      have ih := eval_forsVerifyTreesGen_spec h H pos idxs sig rem (idx + 1)
      simp only [forsVerifyTreesGen]
      by_cases h8 : idx < 8
      · simp only [h8, dite_true, evalWithAnswerFn_bind]
        set t : Fin 8 := ⟨idx, h8⟩
        set leaf := evalWithAnswerFn H (hashForsLeaf pos t (idxs t) (sig t).skVal)
        set root := evalWithAnswerFn H (forsClimb pos t (h + 1) (idxs t) leaf (sig t).auth)
        set acc' : Fin 8 → Bytes 16 := fun k => if k.val == idx then root else acc k
        constructor
        · intro hj
          have hkeep := (ih acc' j).1 (by omega)
          have hne : (j.val == idx) = false := beq_false_of_ne (by omega)
          simp only [acc', hne, Bool.false_eq_true, ite_false] at hkeep
          exact hkeep
        · intro hge hlt
          by_cases hjeq : j.val = idx
          · have hkeep := (ih acc' j).1 (by omega)
            have ht : t = j := Fin.ext hjeq.symm
            rw [hkeep]
            simp only [acc', hjeq, beq_self_eq_true, ite_true, root, leaf, ht]
          · exact (ih acc' j).2 (by omega) (by omega)
      · simp only [h8, dite_false]
        constructor
        · intro hj; exact (ih acc j).1 (by omega)
        · intro hge hlt; have := j.isLt; omega

/-- Symbolic FORS functional completeness for any height `h + 1` (zero concrete tree unfolding). -/
theorem forsVerifyGen_honest (h : Nat) (H : Hash) (pos : BitVec 44) (idxs : Fin 8 → Nat)
    (sk : SecretKey) (hbound : ∀ j : Fin 8, idxs j < 2 * 2 ^ h) :
    let res := evalWithAnswerFn H (forsSignGen h pos idxs sk)
    evalWithAnswerFn H (forsVerifyGen h pos idxs res.2) = res.1 := by
  dsimp only
  simp only [forsSignGen, forsVerifyGen, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  apply congrArg (fun roots => evalWithAnswerFn H (hashForsRoots pos roots))
  funext j
  have hvs := (eval_forsVerifyTreesGen_spec h H pos idxs
    (evalWithAnswerFn H (forsSignTreesGen h pos idxs sk FORS_K 0 (fun _ => 0#128)
      (fun _ => ⟨0#128, fun _ => 0#128⟩))).2 FORS_K 0 (fun _ => 0#128) j).2
    (Nat.zero_le _) (by simp [FORS_K])
  have hss := (eval_forsSignTreesGen_spec h H pos idxs sk FORS_K 0 (fun _ => 0#128)
    (fun _ => ⟨0#128, fun _ => 0#128⟩) j).2 (Nat.zero_le _) (by simp [FORS_K])
  rw [hvs, hss.2, hss.1]
  exact forsTree_climb_honest_zero H pos j sk (idxs j) h (hbound j)

/-- Two-phase FORS functional completeness, symbolic in the heights (`h + 2` for trees `t < k₁`,
`h + 1` for trees `k₁ ≤ t < k₁ + k₂`). -/
theorem forsVerify2Gen_honest (h k₁ k₂ : Nat) (hk : k₁ + k₂ = 8) (H : Hash) (pos : BitVec 44)
    (idxs₁ idxs₂ : Fin 8 → Nat) (sk : SecretKey)
    (hb₁ : ∀ j : Fin 8, idxs₁ j < 2 * 2 ^ (h + 1)) (hb₂ : ∀ j : Fin 8, idxs₂ j < 2 * 2 ^ h) :
    let S₁ := evalWithAnswerFn H (forsSignTreesGen (h + 1) pos idxs₁ sk k₁ 0
      (fun _ => 0#128) (fun _ => ⟨0#128, fun _ => 0#128⟩))
    let S₂ := evalWithAnswerFn H (forsSignTreesGen h pos idxs₂ sk k₂ k₁ S₁.1
      (fun _ => ⟨0#128, fun _ => 0#128⟩))
    let sig := forsMergeSigGen h k₁ S₁.2 S₂.2
    evalWithAnswerFn H (forsVerifyTreesGen h pos idxs₂ (fun t => forsTruncTreeSigGen h (sig t)) k₂ k₁
      (evalWithAnswerFn H (forsVerifyTreesGen (h + 1) pos idxs₁ sig k₁ 0 (fun _ => 0#128)))) =
      S₂.1 := by
  intro S₁ S₂ sig
  funext j
  by_cases hj : j.val < k₁
  · rw [(eval_forsVerifyTreesGen_spec h H pos idxs₂ (fun t => forsTruncTreeSigGen h (sig t)) k₂ k₁
        _ j).1 hj]
    have hs₂ := (eval_forsSignTreesGen_spec h H pos idxs₂ sk k₂ k₁ S₁.1
      (fun _ => ⟨0#128, fun _ => 0#128⟩) j).1 hj
    rw [hs₂.1]
    have hv := (eval_forsVerifyTreesGen_spec (h + 1) H pos idxs₁ sig k₁ 0 (fun _ => 0#128) j).2
      (Nat.zero_le _) (by omega)
    have hs := (eval_forsSignTreesGen_spec (h + 1) H pos idxs₁ sk k₁ 0 (fun _ => 0#128)
      (fun _ => ⟨0#128, fun _ => 0#128⟩) j).2 (Nat.zero_le _) (by omega)
    rw [hv, hs.1]
    have hsig : sig j = S₁.2 j := by
      simp only [sig, forsMergeSigGen, hj, ite_true]
    exact forsTree_climb_honest_sig H pos j sk (idxs₁ j) (h + 1) (hb₁ j) (sig j) (hsig.trans hs.2)
  · have hv := (eval_forsVerifyTreesGen_spec h H pos idxs₂ (fun t => forsTruncTreeSigGen h (sig t))
      k₂ k₁ (evalWithAnswerFn H (forsVerifyTreesGen (h + 1) pos idxs₁ sig k₁ 0 (fun _ => 0#128)))
      j).2 (by omega) (by have := j.isLt; omega)
    have hs := (eval_forsSignTreesGen_spec h H pos idxs₂ sk k₂ k₁ S₁.1
      (fun _ => ⟨0#128, fun _ => 0#128⟩) j).2 (by omega) (by have := j.isLt; omega)
    rw [hv, hs.1]
    have hsig : forsTruncTreeSigGen h (sig j) = S₂.2 j := by
      simp only [sig, forsMergeSigGen, hj, ite_false, forsTruncTreeSigGen_pad]
    exact forsTree_climb_honest_sig H pos j sk (idxs₂ j) h (hb₂ j) _ (hsig.trans hs.2)

/-- **FORS functional completeness:** for any fixed oracle `H`, `forsVerify` recovers the exact
`forsRoot` produced by `forsSign` (long trees `0..5` of height `14`, short trees `6, 7` of
height `13`). -/
theorem forsVerify_honest (H : Hash) (pos : BitVec 44) (idxs : Fin 8 → BitVec 14) (sk : SecretKey) :
    let res := evalWithAnswerFn H (forsSign pos idxs sk)
    evalWithAnswerFn H (forsVerify pos idxs res.2) = res.1 := by
  dsimp only
  simp only [forsSign, forsVerify, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  exact congrArg (fun roots => evalWithAnswerFn H (hashForsRoots pos roots))
    (forsVerify2Gen_honest 12 FORS_K_LONG FORS_K_SHORT rfl H pos (forsIdxLong idxs)
      (forsIdxShort idxs) sk (fun j => by show (idxs j).toNat < 2 * 2 ^ 13; have := (idxs j).isLt; omega)
      (fun j => by
        show (idxs j).toNat % 2 ^ 13 < 2 * 2 ^ 12
        have := Nat.mod_lt (idxs j).toNat (show 0 < 2 ^ 13 by decide); omega))

end ShrincsGolfCandidate.W2.Spec
