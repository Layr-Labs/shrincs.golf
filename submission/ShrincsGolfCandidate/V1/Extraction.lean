import ShrincsGolfCandidate.V1.SecCodec

namespace ShrincsGolfCandidate.V1.Extraction

open ShrincsGolf Requests Digits Spec

/-- A noncanonical input whose node matches the canonical output. -/
def TargetCollision (h : Hash) (actual canonical : Query) : Prop :=
  actual ≠ canonical ∧ loNode (h actual) = loNode (h canonical)

/-- The second-preimage condition at each query of one verification path. -/
def MerkleBinding (combine : Nat → Nat → Node → Node → Node) (leaves : Nat → Node)
    (leafIdx : Nat) (leafVal : Node) : (height : Nat) → (Fin height → Node) → Prop
  | 0, _ => True
  | height + 1, auth =>
    let path := fun i : Fin height => auth ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩
    let cur := merkleClimbF combine leafIdx leafVal height path
    let sib := auth ⟨height, Nat.lt_succ_self _⟩
    let pos := leafIdx / 2 ^ height
    let left := if pos % 2 = 0 then cur else sib
    let right := if pos % 2 = 0 then sib else cur
    let honestLeft := merkleNodeF combine leaves height (2 * (pos / 2))
    let honestRight := merkleNodeF combine leaves height (2 * (pos / 2) + 1)
    (combine (height + 1) (pos / 2) left right =
      combine (height + 1) (pos / 2) honestLeft honestRight →
      left = honestLeft ∧ right = honestRight) ∧
    MerkleBinding combine leaves leafIdx leafVal height path

private theorem sibling_even {n : Nat} (h : n % 2 = 0) : n ^^^ 1 = n + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  cases i with
  | zero =>
    simp only [Nat.testBit_zero]
    have hn : (n + 1) % 2 = 1 := by omega
    simp [h, hn]
  | succ i =>
    have h1 : (1 : Nat).testBit (i + 1) = false := by rw [Nat.testBit_succ]; simp
    have hn : (n + 1) / 2 = n / 2 := by omega
    rw [h1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ, hn]

private theorem sibling_odd {n : Nat} (h : n % 2 = 1) : n ^^^ 1 = n - 1 := by
  have he : (n - 1) % 2 = 0 := by omega
  have hx := sibling_even he
  have hn : n - 1 + 1 = n := by omega
  rw [hn] at hx
  calc
    n ^^^ 1 = ((n - 1) ^^^ 1) ^^^ 1 := by rw [hx]
    _ = n - 1 := by rw [Nat.xor_assoc]; simp

/-- A climb to its canonical root determines the starting node and every sibling,
    provided none of the addressed compression steps has a second preimage. -/
theorem merkle_extract (combine : Nat → Nat → Node → Node → Node)
    (leaves : Nat → Node) (leafIdx : Nat) (leafVal : Node) (height : Nat)
    (auth : Fin height → Node)
    (binding : MerkleBinding combine leaves leafIdx leafVal height auth)
    (root : merkleClimbF combine leafIdx leafVal height auth =
      merkleNodeF combine leaves height (leafIdx / 2 ^ height)) :
    leafVal = leaves leafIdx ∧ auth = merkleAuthF combine leaves height leafIdx := by
  induction height with
  | zero =>
    exact ⟨by simpa [merkleClimbF, merkleNodeF] using root, Subsingleton.elim _ _⟩
  | succ height ih =>
    let pos := leafIdx / 2 ^ height
    let cur := merkleClimbF combine leafIdx leafVal height (fun i => auth ⟨i.val, by omega⟩)
    let sib := auth ⟨height, by omega⟩
    have hdiv : leafIdx / 2 ^ (height + 1) = pos / 2 := by
      simp only [pos, pow_succ, Nat.div_div_eq_div_mul]
    have hroot :
        (if pos % 2 = 0 then combine (height + 1) (pos / 2) cur sib
          else combine (height + 1) (pos / 2) sib cur) =
        combine (height + 1) (pos / 2)
          (merkleNodeF combine leaves height (2 * (pos / 2)))
          (merkleNodeF combine leaves height (2 * (pos / 2) + 1)) := by
      simpa only [merkleClimbF, hdiv, merkleNodeF] using root
    have hchildren : cur = merkleNodeF combine leaves height pos ∧
        sib = merkleNodeF combine leaves height (pos ^^^ 1) := by
      by_cases hp : pos % 2 = 0
      · rw [if_pos hp] at hroot
        have hbind := binding.1
        change (combine (height + 1) (pos / 2) (if pos % 2 = 0 then cur else sib)
          (if pos % 2 = 0 then sib else cur) = _ →
          (if pos % 2 = 0 then cur else sib) = _ ∧ (if pos % 2 = 0 then sib else cur) = _) at hbind
        simp only [hp, if_true] at hbind
        obtain ⟨hl, hr⟩ := hbind hroot
        have hpos : 2 * (pos / 2) = pos := by omega
        rw [hpos] at hl hr
        exact ⟨hl, by simpa only [sibling_even hp] using hr⟩
      · rw [if_neg hp] at hroot
        have hbind := binding.1
        change (combine (height + 1) (pos / 2) (if pos % 2 = 0 then cur else sib)
          (if pos % 2 = 0 then sib else cur) = _ →
          (if pos % 2 = 0 then cur else sib) = _ ∧ (if pos % 2 = 0 then sib else cur) = _) at hbind
        simp only [hp, if_false] at hbind
        obtain ⟨hl, hr⟩ := hbind hroot
        have hpos : 2 * (pos / 2) + 1 = pos := by omega
        have hsib : 2 * (pos / 2) = pos - 1 := by omega
        rw [hpos] at hr
        rw [hsib, ← sibling_odd (by omega : pos % 2 = 1)] at hl
        exact ⟨hr, hl⟩
    obtain ⟨hLeaf, hAuth⟩ := ih _ binding.2 hchildren.1
    refine ⟨hLeaf, funext fun i => ?_⟩
    by_cases hi : i.val < height
    · exact congrFun hAuth ⟨i.val, hi⟩
    · have he : i.val = height := by have := i.isLt; omega
      have hi' : i = ⟨height, Nat.lt_succ_self _⟩ := Fin.ext he
      rw [hi']
      exact hchildren.2

/-- Recover any word of a one-block request. -/
def firstBlockWord (q : Query) (j : Fin 8) : BitVec 64 :=
  q.2.extractLsb' (64 * j.val) 64

theorem firstBlockWord_qBlock1 (a b c d e f g h : BitVec 64) (j : Fin 8) :
    firstBlockWord (qBlock1 a b c d e f g h) j = ![a,b,c,d,e,f,g,h] j := by
  exact unpackWord_packWords _ j

theorem qBlock1_words {a b c d e f g h a' b' c' d' e' f' g' h' : BitVec 64}
    (eq : qBlock1 a b c d e f g h = qBlock1 a' b' c' d' e' f' g' h') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' ∧ f = f' ∧ g = g' ∧ h = h' := by
  have atWord (j : Fin 8) := congrArg (fun q => firstBlockWord q j) eq
  simp only [firstBlockWord_qBlock1] at atWord
  exact ⟨atWord 0, atWord 1, atWord 2, atWord 3, atWord 4, atWord 5, atWord 6, atWord 7⟩

/-- The canonical node at each step of an addressed WOTS chain. -/
def chainNode (h : Hash) (sk : SecretKey) (layer leaf : Nat)
    (tree : BitVec 64) (chain : Fin 22) (step : Nat) : Node :=
  wotsChainF h layer leaf chain.val tree (wotsSecretF h sk layer tree leaf chain) 0 step

theorem chainNode_succ (h : Hash) (sk : SecretKey) (layer leaf : Nat)
    (tree : BitVec 64) (chain : Fin 22) (step : Nat) :
    chainNode h sk layer leaf tree chain (step + 1) =
      loNode (h (reqWotsChain layer leaf chain.val step tree
        (chainNode h sk layer leaf tree chain step))) := by
  unfold chainNode
  rw [← wotsChainF_add h layer leaf chain.val tree _ 0 step 1]
  simp only [wotsChainF]
  rw [Nat.zero_add]

/-- At each step used by the verifier, a query matching the canonical output
    either uses the canonical input or provides a WOTS chain collision. -/
theorem chain_extract (h : Hash) (sk : SecretKey) (layer leaf : Nat)
    (tree : BitVec 64) (chain : Fin 22) (step len : Nat) (value : Node)
    (endpoint : wotsChainF h layer leaf chain.val tree value step len =
      chainNode h sk layer leaf tree chain (step + len)) :
    value = chainNode h sk layer leaf tree chain step ∨
      ∃ offset, offset < len ∧
        TargetCollision h
          (reqWotsChain layer leaf chain.val (step + offset) tree
            (wotsChainF h layer leaf chain.val tree value step offset))
          (reqWotsChain layer leaf chain.val (step + offset) tree
            (chainNode h sk layer leaf tree chain (step + offset))) := by
  induction len generalizing step value with
  | zero => exact Or.inl (by simpa only [wotsChainF, Nat.add_zero] using endpoint)
  | succ len ih =>
    let req := reqWotsChain layer leaf chain.val step tree value
    let next := loNode (h req)
    have hstep : step + (len + 1) = step + 1 + len := by omega
    have hn : wotsChainF h layer leaf chain.val tree next (step + 1) len =
        chainNode h sk layer leaf tree chain (step + 1 + len) := by
      simpa only [wotsChainF, hstep] using endpoint
    rcases ih (step + 1) next hn with he | ⟨offset, ho, hc⟩
    · have he' : next = loNode (h (reqWotsChain layer leaf chain.val step tree
          (chainNode h sk layer leaf tree chain step))) := by rwa [chainNode_succ] at he
      by_cases hv : value = chainNode h sk layer leaf tree chain step
      · exact Or.inl hv
      · refine Or.inr ⟨0, Nat.zero_lt_succ _, ?_, ?_⟩
        · intro eq
          apply hv
          have hwords := qBlock1_words (by
            simpa only [Nat.add_zero, wotsChainF, reqWotsChain] using eq)
          exact Prod.ext (hwords.2.2.1) (hwords.2.2.2.1)
        · simpa only [Nat.add_zero, wotsChainF] using he'
    · refine Or.inr ⟨offset + 1, by omega, ?_⟩
      have hindex : step + (offset + 1) = step + 1 + offset := by omega
      simpa only [hindex, wotsChainF] using hc

theorem input_eq_of_noCollision {α : Type} (h : Hash) (req : α → Query)
    (injective : Function.Injective req) (actual honest : α)
    (clear : ¬ TargetCollision h (req actual) (req honest))
    (eq : loNode (h (req actual)) = loNode (h (req honest))) : actual = honest := by
  apply injective
  by_contra ne
  exact clear ⟨ne, eq⟩

private theorem has_chain_query (d : Node) (valid : digitSum d.1 d.2 = TARGET_SUM) :
    ∃ c : Fin 22, extractDigit d.1 d.2 c < digitMax c := by
  classical
  by_cases h : ∃ c : Fin 22, extractDigit d.1 d.2 c < digitMax c
  · exact h
  · have heq : ∀ c : Fin 22, digitMax c - extractDigit d.1 d.2 c = 0 :=
      fun c => Nat.sub_eq_zero_of_le (Nat.le_of_not_gt (fun hc => h ⟨c, hc⟩))
    have hz := verify_steps_sum d.1 d.2 valid
    simp only [heq, Finset.sum_const_zero] at hz
    exact False.elim ((by decide : (0 : Nat) ≠ 663) hz)

/-- Each layer has a single canonical WOTS signature for its child, selected by
    the first successful grind at its addressed position. -/
def honestLayer (h : Hash) (sk : SecretKey) (l : Fin 5) (tree : BitVec 64)
    (leaf : Nat) (g : BitVec 16 × Node) : LayerSig where
  wots := fun c => chainNode h sk l.val leaf tree c (extractDigit g.2.1 g.2.2 c)
  auth := merkleAuthF (xmssCombineF h l.val tree) (wotsLeafPkF h sk l.val tree) 8 leaf
  ctr := g.1

def layerDigest (h : Hash) (l : Fin 5) (tree : BitVec 64) (leaf : Nat)
    (ctr : BitVec 16) (child : Node) : Node :=
  loNode (h (reqWotsGrind l.val leaf ctr.toNat tree child))

def layerEnds (h : Hash) (s : LayerSig) (l : Fin 5) (tree : BitVec 64) (leaf : Nat)
    (child : Node) (c : Fin 22) : Node :=
  let d := layerDigest h l tree leaf s.ctr child
  let i := extractDigit d.1 d.2 c
  wotsChainF h l.val leaf c.val tree (s.wots c) i (digitMax c - i)

/-- The properties of the actual queries in a layer needed for extraction. -/
structure LayerChecks (h : Hash) (sk : SecretKey) (s : LayerSig) (l : Fin 5)
    (tree : BitVec 64) (leaf : Nat) (child honestChild : Node) : Prop where
  merkle : MerkleBinding (xmssCombineF h l.val tree) (wotsLeafPkF h sk l.val tree) leaf
    (loNode (h (reqWotsCompress l.val leaf tree (layerEnds h s l tree leaf child)))) 8 s.auth
  compress :
    loNode (h (reqWotsCompress l.val leaf tree (layerEnds h s l tree leaf child))) =
      wotsLeafPkF h sk l.val tree leaf →
    layerEnds h s l tree leaf child = fun c => chainNode h sk l.val leaf tree c (digitMax c)
  chain : ∀ c offset,
    let d := layerDigest h l tree leaf s.ctr child
    let start := extractDigit d.1 d.2 c
    let value := wotsChainF h l.val leaf c.val tree (s.wots c) start offset
    offset < digitMax c - start →
    ¬ TargetCollision h
      (reqWotsChain l.val leaf c.val (start + offset) tree value)
      (reqWotsChain l.val leaf c.val (start + offset) tree
        (chainNode h sk l.val leaf tree c (start + offset)))
  exposed : ∀ c,
    let d := layerDigest h l tree leaf s.ctr child
    let i := extractDigit d.1 d.2 c
    i < digitMax c → s.wots c = chainNode h sk l.val leaf tree c i →
      ∃ g, grindCtrF h l.val leaf tree honestChild = some g ∧
        extractDigit g.2.1 g.2.2 c ≤ i
  grind : ∀ g, grindCtrF h l.val leaf tree honestChild = some g →
    layerDigest h l tree leaf s.ctr child = g.2 → child = honestChild ∧ s.ctr = g.1

/-- If a layer stops at its canonical root, any alternate WOTS digest requires
    a query below an exposed chain node. In its absence the layer determines the
    canonical child, counter, chain nodes, and Merkle path. -/
theorem layer_extract (h : Hash) (sk : SecretKey) (s : Sig) (l : Fin 5)
    (curTree : BitVec 64) (child honestChild : Node)
    (checks : LayerChecks h sk (s.layers l) l (curTree >>> 8)
      (curTree &&& 255#64).toNat child honestChild)
    (accepted : verifyLayerStepF h s l curTree child =
      some (curTree >>> 8, xmssRootF h sk l.val (curTree >>> 8))) :
    ∃ g, grindCtrF h l.val (curTree &&& 255#64).toNat (curTree >>> 8) honestChild = some g ∧
      child = honestChild ∧
      s.layers l = honestLayer h sk l (curTree >>> 8) (curTree &&& 255#64).toNat g := by
  let leaf := (curTree &&& 255#64).toNat
  let tree := curTree >>> 8
  let ls := s.layers l
  let d := layerDigest h l tree leaf ls.ctr child
  let start (c : Fin 22) := extractDigit d.1 d.2 c
  let ends (c : Fin 22) := wotsChainF h l.val leaf c.val tree
    (ls.wots c) (start c) (digitMax c - start c)
  change (if digitSum d.1 d.2 = TARGET_SUM then
      some (tree, merkleClimbF (xmssCombineF h l.val tree) leaf
        (loNode (h (reqWotsCompress l.val leaf tree ends))) 8 ls.auth)
    else none) = some (tree, xmssRootF h sk l.val tree) at accepted
  by_cases valid : digitSum d.1 d.2 = TARGET_SUM
  swap
  · rw [if_neg valid] at accepted
    simp only [reduceCtorEq] at accepted
  rw [if_pos valid] at accepted
  have top := congrArg Prod.snd (Option.some.inj accepted)
  have hleaf : leaf < 2 ^ 8 := by
    simpa only [leaf, BitVec.toNat_and] using
      (Nat.lt_of_le_of_lt Nat.and_le_right (by decide : (255#64).toNat < 2 ^ 8))
  have top' : merkleClimbF (xmssCombineF h l.val tree) leaf
      (loNode (h (reqWotsCompress l.val leaf tree ends))) 8 ls.auth =
      merkleNodeF (xmssCombineF h l.val tree) (wotsLeafPkF h sk l.val tree) 8
        (leaf / 2 ^ 8) := by
    rw [Nat.div_eq_of_lt hleaf]
    exact top
  obtain ⟨hleafPk, hauth⟩ := merkle_extract _ _ _ _ _ _ checks.merkle top'
  have hend := checks.compress hleafPk
  have hwots (c : Fin 22) : ls.wots c = chainNode h sk l.val leaf tree c (start c) := by
    have hc : ends c = chainNode h sk l.val leaf tree c (digitMax c) := congrFun hend c
    have hmax := extractDigit_le_max d.1 d.2 c
    have hindex : start c + (digitMax c - start c) = digitMax c := Nat.add_sub_of_le hmax
    have hc' : ends c = chainNode h sk l.val leaf tree c (start c + (digitMax c - start c)) :=
      hc.trans (congrArg (chainNode h sk l.val leaf tree c) hindex.symm)
    rcases chain_extract h sk l.val leaf tree c (start c) (digitMax c - start c)
      (ls.wots c) hc' with he | ⟨offset, ho, hb⟩
    · exact he
    · exact False.elim (checks.chain c offset ho hb)
  obtain ⟨c, hc⟩ := has_chain_query d valid
  obtain ⟨g, hg, _⟩ := checks.exposed c hc (hwots c)
  obtain ⟨_, hsum, _⟩ := grindCtrF_spec hg
  have hd : d = g.2 := by
    by_contra hne
    obtain ⟨c', hlt⟩ := wotsC_incomparable valid hsum hne
    have hmax := extractDigit_le_max g.2.1 g.2.2 c'
    obtain ⟨g', hg', hle⟩ := checks.exposed c' (hlt.trans_le hmax) (hwots c')
    have heq := Option.some.inj (hg.symm.trans hg')
    subst g'
    exact (Nat.not_lt_of_ge hle) hlt
  obtain ⟨hchild, hctr⟩ := checks.grind g hg hd
  refine ⟨g, hg, hchild, ?_⟩
  have hw : ls.wots = (honestLayer h sk l tree leaf g).wots := by
    funext c
    simpa only [start, hd, honestLayer] using hwots c
  have ext {a b : LayerSig} (w : a.wots = b.wots)
      (p : a.auth = b.auth) (c : a.ctr = b.ctr) : a = b := by
    cases a
    cases b
    simp only [LayerSig.mk.injEq]
    exact ⟨w, p, c⟩
  exact ext hw hauth hctr

def honestForsTree (h : Hash) (sk : SecretKey) (tree : BitVec 64) (k : Fin 9)
    (idx : Nat) : ForsTreeSig where
  skLeaf := forsSecretF h sk tree k idx
  auth := merkleAuthF (forsCombineF h tree k) (forsLeafPkF h sk tree k) 16 idx

def forsTreeRoot (h : Hash) (tree : BitVec 64) (k : Fin 9) (idx : Nat) (s : ForsTreeSig) : Node :=
  merkleClimbF (forsCombineF h tree k) idx
    (loNode (h (reqForsLeaf k.val idx tree s.skLeaf))) 16 s.auth

def honestForsRoots (h : Hash) (sk : SecretKey) (tree : BitVec 64) (k : Fin 9) : Node :=
  merkleNodeF (forsCombineF h tree k) (forsLeafPkF h sk tree k) 16 0

def forsRoots (h : Hash) (tree : BitVec 64) (idx : Fin 9 → Nat) (s : Sig) (k : Fin 9) : Node :=
  forsTreeRoot h tree k (idx k) (s.fors k)

structure ForsChecks (h : Hash) (sk : SecretKey) (tree : BitVec 64)
    (idx : Fin 9 → Nat) (s : Sig) : Prop where
  merkle : ∀ k, MerkleBinding (forsCombineF h tree k) (forsLeafPkF h sk tree k) (idx k)
    (loNode (h (reqForsLeaf k.val (idx k) tree (s.fors k).skLeaf))) 16 (s.fors k).auth
  compress : loNode (h (reqForsCompress tree (forsRoots h tree idx s))) = forsRootF h sk tree →
    forsRoots h tree idx s = honestForsRoots h sk tree
  leaf : ∀ k, loNode (h (reqForsLeaf k.val (idx k) tree (s.fors k).skLeaf)) =
    forsLeafPkF h sk tree k (idx k) →
    (s.fors k).skLeaf = forsSecretF h sk tree k (idx k)

/-- Binding at the FORS root recovers all nine canonical secrets and paths. -/
theorem fors_extract (h : Hash) (sk : SecretKey) (tree : BitVec 64)
    (idx : Fin 9 → Nat) (s : Sig) (bounded : ∀ k, idx k < 2 ^ 16)
    (checks : ForsChecks h sk tree idx s)
    (root : loNode (h (reqForsCompress tree (forsRoots h tree idx s))) = forsRootF h sk tree) :
    s.fors = fun k => honestForsTree h sk tree k (idx k) := by
  have hs := checks.compress root
  funext k
  have hk := congrFun hs k
  have hk' : forsTreeRoot h tree k (idx k) (s.fors k) =
      merkleNodeF (forsCombineF h tree k) (forsLeafPkF h sk tree k) 16 (idx k / 2 ^ 16) := by
    rw [Nat.div_eq_of_lt (bounded k)]
    exact hk
  obtain ⟨hleaf, hauth⟩ := merkle_extract _ _ _ _ _ _ (checks.merkle k) hk'
  have hsk := checks.leaf k hleaf
  cases hsig : s.fors k
  rw [hsig] at hsk hauth
  simpa only [honestForsTree, ForsTreeSig.mk.injEq] using And.intro hsk hauth

/-- The grind request includes the full counter and child node. -/
theorem grind_input_injective (l leaf : Nat) (tree : BitVec 64) :
    Function.Injective (fun x : BitVec 16 × Node =>
      reqWotsGrind l leaf x.1.toNat tree x.2) := by
  intro x y heq
  have hw := qBlock1_words (by simpa only [reqWotsGrind] using heq)
  refine Prod.ext ?_ (Prod.ext hw.2.2.1 hw.2.2.2.1)
  apply BitVec.eq_of_toNat_eq
  have hh := congrArg BitVec.toNat hw.1
  simp only [w0Hdr, BitVec.toNat_ofNat] at hh
  have hx := x.1.isLt
  have hy := y.1.isLt
  omega

/-- If the digest is canonical, the verifier has either used the same grind
    input or found an addressed second preimage of that digest. -/
theorem grind_extract (h : Hash) (l : Fin 5) (tree : BitVec 64) (leaf : Nat)
    (ctr : BitVec 16) (child honestChild : Node) (g : BitVec 16 × Node)
    (hg : grindCtrF h l.val leaf tree honestChild = some g)
    (hd : layerDigest h l tree leaf ctr child = g.2) :
    (child = honestChild ∧ ctr = g.1) ∨
      TargetCollision h (reqWotsGrind l.val leaf ctr.toNat tree child)
        (reqWotsGrind l.val leaf g.1.toNat tree honestChild) := by
  obtain ⟨canonical, _, _⟩ := grindCtrF_spec hg
  by_cases same : reqWotsGrind l.val leaf ctr.toNat tree child =
      reqWotsGrind l.val leaf g.1.toNat tree honestChild
  · have eq : (ctr, child) = (g.1, honestChild) := grind_input_injective l.val leaf tree same
    exact Or.inl ⟨congrArg Prod.snd eq, congrArg Prod.fst eq⟩
  · exact Or.inr ⟨same, hd.trans canonical.symm⟩

def treeAt (tree : BitVec 64) (layer : Nat) : BitVec 64 :=
  tree >>> (8 * layer)

theorem treeAt_succ (tree : BitVec 64) (layer : Nat) :
    treeAt tree (layer + 1) = treeAt tree layer >>> 8 := by
  apply BitVec.eq_of_toNat_eq
  simp only [treeAt, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, ← pow_add, Nat.mul_succ]

def leafAt (tree : BitVec 64) (layer : Nat) : Nat :=
  (treeAt tree layer &&& 255#64).toNat

def childAt (h : Hash) (sk : SecretKey) (tree : BitVec 64) (layer : Nat) : Node :=
  if layer = 0 then forsRootF h sk tree
  else xmssRootF h sk (layer - 1) (treeAt tree layer)

/-- Extract all five layers by starting at the public key and successively
    determining the child root at each layer. -/
theorem layers_extract (h : Hash) (sk : SecretKey) (tree : BitVec 64) (s : Sig)
    (roots : Nat → Node)
    (steps : ∀ l : Fin 5, verifyLayerStepF h s l (treeAt tree l.val) (roots l.val) =
      some (treeAt tree (l.val + 1), roots (l.val + 1)))
    (checks : ∀ l : Fin 5, LayerChecks h sk (s.layers l) l (treeAt tree (l.val + 1))
      (leafAt tree l.val) (roots l.val) (childAt h sk tree l.val))
    (top : roots 5 = childAt h sk tree 5) :
    roots 0 = forsRootF h sk tree ∧
      ∀ l : Fin 5, ∃ g,
        grindCtrF h l.val (leafAt tree l.val) (treeAt tree (l.val + 1))
          (childAt h sk tree l.val) = some g ∧
        s.layers l = honestLayer h sk l (treeAt tree (l.val + 1)) (leafAt tree l.val) g := by
  have step (l : Fin 5) (next : roots (l.val + 1) = childAt h sk tree (l.val + 1)) :
      ∃ g, grindCtrF h l.val (leafAt tree l.val) (treeAt tree (l.val + 1))
        (childAt h sk tree l.val) = some g ∧ roots l.val = childAt h sk tree l.val ∧
        s.layers l = honestLayer h sk l (treeAt tree (l.val + 1)) (leafAt tree l.val) g := by
    have hc := checks l
    have hs := steps l
    rw [next] at hs
    have hchild : childAt h sk tree (l.val + 1) =
        xmssRootF h sk l.val (treeAt tree (l.val + 1)) := by
      simp only [childAt, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    rw [hchild, treeAt_succ] at hs
    rw [treeAt_succ] at hc ⊢
    exact layer_extract h sk s l _ _ _ hc hs
  have all (offset : Nat) (bound : offset ≤ 5) :
      roots (5 - offset) = childAt h sk tree (5 - offset) := by
    induction offset with
    | zero => exact top
    | succ i ih =>
      let l : Fin 5 := ⟨5 - (i + 1), by omega⟩
      have hl : l.val + 1 = 5 - i := by dsimp [l]; omega
      obtain ⟨_, _, eq, _⟩ := step l (by rw [hl]; exact ih (by omega))
      exact eq
  refine ⟨all 5 le_rfl, fun l => ?_⟩
  have hidx : 5 - (4 - l.val) = l.val + 1 := by have := l.isLt; omega
  have hn := all (4 - l.val) (by omega)
  rw [hidx] at hn
  obtain ⟨g, hg, _, hs⟩ := step l hn
  exact ⟨g, hg, hs⟩

private theorem verifyLayerStepF_tree (h : Hash) (s : Sig) (l : Fin 5)
    (tree next : BitVec 64) (child root : Node)
    (step : verifyLayerStepF h s l tree child = some (next, root)) : next = tree >>> 8 := by
  simp only [verifyLayerStepF] at step
  split at step
  · exact (congrArg Prod.fst (Option.some.inj step)).symm
  · simp only [reduceCtorEq] at step

attribute [local irreducible] verifyLayerStepF

/-- The five addressed verifier steps, indexed by the roots they consume. -/
def VerifyPath (h : Hash) (s : Sig) (tree : BitVec 64) (roots : Nat → Node) : Prop :=
  ∀ l : Fin 5, verifyLayerStepF h s l (treeAt tree l.val) (roots l.val) =
    some (treeAt tree (l.val + 1), roots (l.val + 1))

theorem verification_path (h : Hash) (s : Sig) (tree : BitVec 64) (child root : Node)
    (accepted : verifyAllLayersF h s tree child = some root) :
    ∃ roots, roots 0 = child ∧ roots 5 = root ∧ VerifyPath h s tree roots := by
  have ht0 : treeAt tree 0 = tree := by simp [treeAt]
  unfold verifyAllLayersF at accepted
  cases h0 : verifyLayerStepF h s 0 tree child with
  | none => simp only [h0, reduceCtorEq] at accepted
  | some output =>
    obtain ⟨t1, r1⟩ := output
    have e1 : t1 = treeAt tree 1 :=
      (verifyLayerStepF_tree _ _ _ _ _ _ _ h0).trans (by rw [treeAt_succ, ht0])
    subst t1
    rw [h0] at accepted
    dsimp only at accepted
    cases h1 : verifyLayerStepF h s 1 (treeAt tree 1) r1 with
    | none => simp only [h1, reduceCtorEq] at accepted
    | some output =>
      obtain ⟨t2, r2⟩ := output
      have e2 : t2 = treeAt tree 2 :=
        (verifyLayerStepF_tree _ _ _ _ _ _ _ h1).trans (treeAt_succ tree 1).symm
      subst t2
      rw [h1] at accepted
      dsimp only at accepted
      cases h2 : verifyLayerStepF h s 2 (treeAt tree 2) r2 with
      | none => simp only [h2, reduceCtorEq] at accepted
      | some output =>
        obtain ⟨t3, r3⟩ := output
        have e3 : t3 = treeAt tree 3 :=
          (verifyLayerStepF_tree _ _ _ _ _ _ _ h2).trans (treeAt_succ tree 2).symm
        subst t3
        rw [h2] at accepted
        dsimp only at accepted
        cases h3 : verifyLayerStepF h s 3 (treeAt tree 3) r3 with
        | none => simp only [h3, reduceCtorEq] at accepted
        | some output =>
          obtain ⟨t4, r4⟩ := output
          have e4 : t4 = treeAt tree 4 :=
            (verifyLayerStepF_tree _ _ _ _ _ _ _ h3).trans (treeAt_succ tree 3).symm
          subst t4
          rw [h3] at accepted
          dsimp only at accepted
          cases h4 : verifyLayerStepF h s 4 (treeAt tree 4) r4 with
          | none => simp only [h4, reduceCtorEq] at accepted
          | some output =>
            obtain ⟨t5, r5⟩ := output
            have e5 : t5 = treeAt tree 5 :=
              (verifyLayerStepF_tree _ _ _ _ _ _ _ h4).trans (treeAt_succ tree 4).symm
            subst t5
            rw [h4] at accepted
            dsimp only at accepted
            have hr5 : r5 = root := Option.some.inj accepted
            let roots : Nat → Node := fun i =>
              ([child, r1, r2, r3, r4, r5] : List Node)[i]?.getD (0#64, 0#64)
            refine ⟨roots, rfl, hr5, ?_⟩
            intro l
            fin_cases l
            · change verifyLayerStepF h s (0 : Fin 5) (treeAt tree 0) child =
                some (treeAt tree 1, r1)
              rw [ht0]
              exact h0
            · exact h1
            · exact h2
            · exact h3
            · exact h4

theorem treeAt_top (dig : BitVec 256) : treeAt (parseDigest dig).1 5 = 0#64 := by
  have h40 := (dig.extractLsb' 0 40).isLt
  have h64 : (dig.extractLsb' 0 40).toNat < 2 ^ 64 := h40.trans (by decide)
  apply BitVec.eq_of_toNat_eq
  simp only [treeAt, parseDigest, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h64, Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt h40

/-- Acceptance and the absence of the local verification failures determine
    all the signature fields except the message randomizer. -/
theorem accepted_fields (h : Hash) (sk : SecretKey) (msg : Message) (s : Sig)
    (accepted : v1VerifyStructF h msg (v1KeygenF h sk) s = true)
    (forsChecks : let digest := parseDigest (h (reqHMsg s.rand msg))
      ForsChecks h sk digest.1 digest.2 s)
    (layerChecks : let digest := parseDigest (h (reqHMsg s.rand msg))
      ∀ roots, roots 0 = loNode (h (reqForsCompress digest.1 (forsRoots h digest.1 digest.2 s))) →
        VerifyPath h s digest.1 roots →
        ∀ l : Fin 5, LayerChecks h sk (s.layers l) l (treeAt digest.1 (l.val + 1))
          (leafAt digest.1 l.val) (roots l.val) (childAt h sk digest.1 l.val)) :
    let digest := parseDigest (h (reqHMsg s.rand msg))
    s.fors = (fun k => honestForsTree h sk digest.1 k (digest.2 k)) ∧
      ∀ l : Fin 5, ∃ g,
        grindCtrF h l.val (leafAt digest.1 l.val) (treeAt digest.1 (l.val + 1))
          (childAt h sk digest.1 l.val) = some g ∧
        s.layers l = honestLayer h sk l (treeAt digest.1 (l.val + 1)) (leafAt digest.1 l.val) g := by
  let dig := h (reqHMsg s.rand msg)
  let tree := (parseDigest dig).1
  let idx := (parseDigest dig).2
  let child := loNode (h (reqForsCompress tree (forsRoots h tree idx s)))
  unfold v1VerifyStructF at accepted
  dsimp only at accepted
  change (match verifyAllLayersF h s tree child with
    | some root => decide (root = unpackNode (v1KeygenF h sk))
    | none => false) = true at accepted
  cases hverify : verifyAllLayersF h s tree child with
  | none => simp only [hverify, Bool.false_eq_true] at accepted
  | some root =>
    have hroot : root = xmssRootF h sk 4 (0#64) := by
      simpa only [hverify, decide_eq_true_eq, v1KeygenF, unpackNode_packNode] using accepted
    obtain ⟨roots, hchild, htop, steps⟩ := verification_path h s tree child root hverify
    have hfinal : roots 5 = childAt h sk tree 5 := by
      rw [htop, hroot]
      change _ = xmssRootF h sk 4 (treeAt tree 5)
      rw [treeAt_top dig]
    obtain ⟨h0, hall⟩ := layers_extract h sk tree s roots steps (layerChecks roots hchild steps) hfinal
    exact ⟨fors_extract h sk tree idx s (fun k => (dig.extractLsb' (64 + 16 * k.val) 16).isLt)
      forsChecks (hchild.symm.trans h0), hall⟩

/-- The signer returns the extracted signature whenever its randomizer is the
    signer's deterministic randomizer for this message. -/
theorem sign_of_canonical (h : Hash) (sk : SecretKey) (msg : Message) (s : Sig)
    (rand : s.rand = loNode (h (reqPrfMsg (skPrf sk) msg)))
    (fields :
      let digest := parseDigest (h (reqHMsg s.rand msg))
      s.fors = (fun k => honestForsTree h sk digest.1 k (digest.2 k)) ∧
        ∀ l : Fin 5, ∃ g,
          grindCtrF h l.val (leafAt digest.1 l.val) (treeAt digest.1 (l.val + 1))
            (childAt h sk digest.1 l.val) = some g ∧
          s.layers l = honestLayer h sk l (treeAt digest.1 (l.val + 1)) (leafAt digest.1 l.val) g) :
    v1SignStructF h sk msg = some s := by
  classical
  let d := parseDigest (h (reqHMsg s.rand msg))
  let grinds (l : Fin 5) := Classical.choose (fields.2 l)
  have eq (l : Fin 5) : grindCtrF h l.val (leafAt d.1 l.val) (treeAt d.1 (l.val + 1))
      (childAt h sk d.1 l.val) = some (grinds l) := (Classical.choose_spec (fields.2 l)).1
  have layer (l : Fin 5) :
      s.layers l = honestLayer h sk l (treeAt d.1 (l.val + 1)) (leafAt d.1 l.val) (grinds l) :=
    (Classical.choose_spec (fields.2 l)).2
  unfold v1SignStructF
  rw [← rand]
  change (do
    let g0 ← grindCtrF h 0 (leafAt d.1 0) (treeAt d.1 1) (childAt h sk d.1 0)
    let g1 ← grindCtrF h 1 (leafAt d.1 1) (treeAt d.1 2) (childAt h sk d.1 1)
    let g2 ← grindCtrF h 2 (leafAt d.1 2) (treeAt d.1 3) (childAt h sk d.1 2)
    let g3 ← grindCtrF h 3 (leafAt d.1 3) (treeAt d.1 4) (childAt h sk d.1 3)
    let g4 ← grindCtrF h 4 (leafAt d.1 4) (treeAt d.1 5) (childAt h sk d.1 4)
    pure { rand := s.rand
           fors := fun k => honestForsTree h sk d.1 k (d.2 k)
           layers := fun l => honestLayer h sk l (treeAt d.1 (l.val + 1)) (leafAt d.1 l.val)
             (![g0, g1, g2, g3, g4] l) }) = some s
  have eq0 : grindCtrF h 0 (leafAt d.1 0) (treeAt d.1 1) (childAt h sk d.1 0) =
      some (grinds 0) := eq 0
  have eq1 : grindCtrF h 1 (leafAt d.1 1) (treeAt d.1 2) (childAt h sk d.1 1) =
      some (grinds 1) := eq 1
  have eq2 : grindCtrF h 2 (leafAt d.1 2) (treeAt d.1 3) (childAt h sk d.1 2) =
      some (grinds 2) := eq 2
  have eq3 : grindCtrF h 3 (leafAt d.1 3) (treeAt d.1 4) (childAt h sk d.1 3) =
      some (grinds 3) := eq 3
  have eq4 : grindCtrF h 4 (leafAt d.1 4) (treeAt d.1 5) (childAt h sk d.1 4) =
      some (grinds 4) := eq 4
  rw [eq0, eq1, eq2, eq3, eq4]
  dsimp only [Bind.bind, Option.bind, Pure.pure]
  apply congrArg some
  have vec (l : Fin 5) : ![grinds 0, grinds 1, grinds 2, grinds 3, grinds 4] l = grinds l := by
    fin_cases l <;> rfl
  simp only [vec]
  have ext {a b : Sig} (r : a.rand = b.rand) (f : a.fors = b.fors)
      (ls : a.layers = b.layers) : a = b := by
    cases a
    cases b
    simp only [Sig.mk.injEq]
    exact ⟨r, f, ls⟩
  exact ext rfl fields.1.symm (funext fun l => (layer l).symm)

/-- Actual and canonical requests paired at each addressed verification step. -/
def merkleTrace (h : Hash) (req : Nat → Nat → Node × Node → Query)
    (leaves : Nat → Node) (idx : Nat) (leaf : Node) :
    (height : Nat) → (Fin height → Node) → List (Query × Query)
  | 0, _ => []
  | height + 1, auth =>
    let combine := fun level pos left right => loNode (h (req level pos (left, right)))
    let path := fun i : Fin height => auth ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩
    let cur := merkleClimbF combine idx leaf height path
    let sib := auth ⟨height, Nat.lt_succ_self _⟩
    let pos := idx / 2 ^ height
    let left := if pos % 2 = 0 then cur else sib
    let right := if pos % 2 = 0 then sib else cur
    let honestLeft := merkleNodeF combine leaves height (2 * (pos / 2))
    let honestRight := merkleNodeF combine leaves height (2 * (pos / 2) + 1)
    (req (height + 1) (pos / 2) (left, right), req (height + 1) (pos / 2) (honestLeft, honestRight)) ::
      merkleTrace h req leaves idx leaf height path

theorem merkleBinding_of_clear (h : Hash) (req : Nat → Nat → Node × Node → Query)
    (inj : ∀ level pos, Function.Injective (req level pos))
    (leaves : Nat → Node) (idx : Nat) (leaf : Node) (height : Nat) (auth : Fin height → Node)
    (clear : ∀ pair ∈ merkleTrace h req leaves idx leaf height auth, ¬ TargetCollision h pair.1 pair.2) :
    MerkleBinding (fun level pos left right => loNode (h (req level pos (left, right))))
      leaves idx leaf height auth := by
  induction height with
  | zero => trivial
  | succ height ih =>
    let combine := fun level pos left right => loNode (h (req level pos (left, right)))
    let path := fun i : Fin height => auth ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩
    let cur := merkleClimbF combine idx leaf height path
    let sib := auth ⟨height, Nat.lt_succ_self _⟩
    let pos := idx / 2 ^ height
    let actual := (if pos % 2 = 0 then cur else sib, if pos % 2 = 0 then sib else cur)
    let honest := (merkleNodeF combine leaves height (2 * (pos / 2)),
      merkleNodeF combine leaves height (2 * (pos / 2) + 1))
    let wire := req (height + 1) (pos / 2)
    change (∀ pair ∈ (wire actual, wire honest) :: merkleTrace h req leaves idx leaf height path,
      ¬ TargetCollision h pair.1 pair.2) at clear
    constructor
    · intro hm
      have hh := input_eq_of_noCollision h wire (inj _ _) actual honest
        (clear (wire actual, wire honest) List.mem_cons_self) hm
      exact ⟨congrArg Prod.fst hh, congrArg Prod.snd hh⟩
    · exact ih path (fun q hq => clear q (List.mem_cons_of_mem _ hq))

theorem xmss_payload_injective (layer height idx : Nat) (tree : BitVec 64) :
    Function.Injective (fun p : Node × Node => reqXmssNode layer height idx tree p.1 p.2) := by
  intro a b eq
  have hw := qBlock1_words (by simpa only [reqXmssNode] using eq)
  exact Prod.ext (Prod.ext hw.2.2.1 hw.2.2.2.1) (Prod.ext hw.2.2.2.2.1 hw.2.2.2.2.2.1)

theorem forsNode_payload_injective (k height idx : Nat) (tree : BitVec 64) :
    Function.Injective (fun p : Node × Node => reqForsNode k height idx tree p.1 p.2) := by
  intro a b eq
  have hw := qBlock1_words (by simpa only [reqForsNode] using eq)
  exact Prod.ext (Prod.ext hw.2.2.1 hw.2.2.2.1) (Prod.ext hw.2.2.2.2.1 hw.2.2.2.2.2.1)

theorem forsLeaf_payload_injective (k idx : Nat) (tree : BitVec 64) :
    Function.Injective (reqForsLeaf k idx tree) := by
  intro a b eq
  have hw := qBlock1_words (by simpa only [reqForsLeaf] using eq)
  exact Prod.ext hw.2.2.1 hw.2.2.2.1

theorem forsChecks_of_clear (h : Hash) (sk : SecretKey) (tree : BitVec 64)
    (idx : Fin 9 → Nat) (s : Sig)
    (nodes : ∀ k (pair : Query × Query), pair ∈ merkleTrace h
      (fun level pos p => reqForsNode k.val level pos tree p.1 p.2)
      (forsLeafPkF h sk tree k) (idx k)
      (loNode (h (reqForsLeaf k.val (idx k) tree (s.fors k).skLeaf))) 16 (s.fors k).auth →
      ¬ TargetCollision h pair.1 pair.2)
    (compress : ¬ TargetCollision h (reqForsCompress tree (forsRoots h tree idx s))
      (reqForsCompress tree (honestForsRoots h sk tree)))
    (secrets : ∀ k, ¬ TargetCollision h
      (reqForsLeaf k.val (idx k) tree (s.fors k).skLeaf)
      (reqForsLeaf k.val (idx k) tree (forsSecretF h sk tree k (idx k)))) :
    ForsChecks h sk tree idx s := by
  constructor
  · intro k
    exact merkleBinding_of_clear h _ (fun level pos => forsNode_payload_injective k.val level pos tree)
      _ _ _ _ _ (nodes k)
  · exact input_eq_of_noCollision h _ (SecCodec.forsCompress_payload_injective tree) _ _ compress
  · intro k
    exact input_eq_of_noCollision h _ (forsLeaf_payload_injective k.val (idx k) tree) _ _ (secrets k)

theorem layerChecks_of_clear (h : Hash) (sk : SecretKey) (s : LayerSig) (l : Fin 5)
    (tree : BitVec 64) (leaf : Nat) (child honestChild : Node)
    (nodes : ∀ pair ∈ merkleTrace h
      (fun level pos p => reqXmssNode l.val level pos tree p.1 p.2)
      (wotsLeafPkF h sk l.val tree) leaf
      (loNode (h (reqWotsCompress l.val leaf tree (layerEnds h s l tree leaf child))))
      8 s.auth, ¬ TargetCollision h pair.1 pair.2)
    (compress : ¬ TargetCollision h (reqWotsCompress l.val leaf tree (layerEnds h s l tree leaf child))
      (reqWotsCompress l.val leaf tree (fun c => chainNode h sk l.val leaf tree c (digitMax c))))
    (chains : ∀ c offset,
      let d := layerDigest h l tree leaf s.ctr child
      let start := extractDigit d.1 d.2 c
      let value := wotsChainF h l.val leaf c.val tree (s.wots c) start offset
      offset < digitMax c - start →
      ¬ TargetCollision h
        (reqWotsChain l.val leaf c.val (start + offset) tree value)
        (reqWotsChain l.val leaf c.val (start + offset) tree
          (chainNode h sk l.val leaf tree c (start + offset))))
    (exposed : ∀ c,
      let d := layerDigest h l tree leaf s.ctr child
      let i := extractDigit d.1 d.2 c
      i < digitMax c → s.wots c = chainNode h sk l.val leaf tree c i →
        ∃ g, grindCtrF h l.val leaf tree honestChild = some g ∧
          extractDigit g.2.1 g.2.2 c ≤ i)
    (grind : ∀ g, grindCtrF h l.val leaf tree honestChild = some g →
      ¬ TargetCollision h (reqWotsGrind l.val leaf s.ctr.toNat tree child)
        (reqWotsGrind l.val leaf g.1.toNat tree honestChild)) :
    LayerChecks h sk s l tree leaf child honestChild := by
  refine ⟨?_, ?_, chains, exposed, ?_⟩
  · exact merkleBinding_of_clear h _ (fun level pos => xmss_payload_injective l.val level pos tree)
      _ _ _ _ _ nodes
  · exact input_eq_of_noCollision h _ (SecCodec.wotsCompress_payload_injective l.val leaf tree)
      _ _ compress
  · intro g hg hd
    exact (grind_extract h l tree leaf s.ctr child honestChild g hg hd).resolve_right (grind g hg)

private theorem message_eq_of_words {m n : Message}
    (h0 : m.extractLsb' 0 64 = n.extractLsb' 0 64)
    (h1 : m.extractLsb' 64 64 = n.extractLsb' 64 64)
    (h2 : m.extractLsb' 128 64 = n.extractLsb' 128 64)
    (h3 : m.extractLsb' 192 64 = n.extractLsb' 192 64) : m = n := by
  have slice {offset : Nat} (hs : m.extractLsb' offset 64 = n.extractLsb' offset 64)
      (i : Nat) (lo : offset ≤ i) (hi : i < offset + 64) :
      m.getLsbD i = n.getLsbD i := by
    have eq := congrArg (fun w : BitVec 64 => w.getLsbD (i - offset)) hs
    have hd : i - offset < 64 := by omega
    simpa only [BitVec.getLsbD_extractLsb', hd, Nat.add_sub_of_le lo, decide_true,
      Bool.true_and] using eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases b0 : i < 64
  · exact slice h0 i (Nat.zero_le _) b0
  · by_cases b1 : i < 128
    · exact slice h1 i (by omega) b1
    · by_cases b2 : i < 192
      · exact slice h2 i (by omega) b2
      · exact slice h3 i (by omega) hi

theorem hMsg_input_injective :
    Function.Injective (fun x : Node × Message => reqHMsg x.1 x.2) := by
  intro x y he
  have h := qBlock1_words (by simpa only [reqHMsg] using he)
  exact Prod.ext (Prod.ext h.2.2.1 h.2.2.2.1)
    (message_eq_of_words h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2)

end ShrincsGolfCandidate.V1.Extraction
