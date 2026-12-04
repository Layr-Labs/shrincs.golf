import ShrincsGolfCandidate.V1.SecBlindGame
import ShrincsGolfCandidate.V1.SecAdvance

namespace ShrincsGolfCandidate.V1.SecFinalTransfer

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Requests Spec Digits
open SecBlindGame (Address Frame)

private theorem fixed_readPlan_discard {α : Type} (h : Hash) (plan : SecBlindGame.Plan)
    (cache : SecBlindGame.Cache) (p : OracleComp World α) :
    simulateQ (SecTransfer.fixed h) (SecBlindGame.readPlan plan cache >>= fun _ => p) =
      simulateQ (SecTransfer.fixed h) p := by
  induction plan generalizing cache with
  | nil => simp only [SecBlindGame.readPlan, pure_bind]
  | cons next rest ih =>
    simp only [SecBlindGame.readPlan, bind_assoc, simulateQ_bind, simulateQ_spec_query,
      SecTransfer.fixed, pure_bind]
    simpa only [simulateQ_bind] using ih (cache.cacheQuery (next cache) (h (next cache)))

theorem fresh_of_distinct_labels {ι : Type} (label : Query → ι)
    (steps : List (ι × (SecBlindGame.Cache → Query))) (cache : SecBlindGame.Cache)
    (distinct : (steps.map Prod.fst).Nodup)
    (labels : ∀ e ∈ steps, ∀ c, label (e.2 c) = e.1)
    (uncached : ∀ q, label q ∈ steps.map Prod.fst → cache q = none) :
    SecBlindGame.Fresh (steps.map Prod.snd) cache := by
  induction steps generalizing cache with
  | nil => trivial
  | cons e rest ih =>
    simp only [List.map_cons, List.nodup_cons] at distinct uncached
    change cache (e.2 cache) = none ∧
      ∀ value, SecBlindGame.Fresh (rest.map Prod.snd) (cache.cacheQuery (e.2 cache) value)
    have tag := labels e List.mem_cons_self cache
    refine ⟨uncached _ (by rw [tag]; exact List.mem_cons_self), ?_⟩
    intro value
    refine ih _ distinct.2 (fun u hu => labels u (List.mem_cons_of_mem _ hu)) ?_
    intro q hq
    have ne : q ≠ e.2 cache := by
      intro eq
      rw [eq, tag] at hq
      exact distinct.1 hq
    rw [QueryCache.cacheQuery_of_ne _ _ ne]
    exact uncached q (List.mem_cons_of_mem _ hq)

/-- An adaptively addressed planting plan can draw its rows before the
    experiment runs and supply the resulting cache to the shared oracle. -/
theorem planting_law {α : Type} (plan : SecBlindGame.Plan) (fresh : SecBlindGame.Fresh plan ∅)
    (p : OracleComp World α) :
    𝒮[(simulateQ SecTransfer.shared p).run' ∅] =
      𝒮[SecBlindGame.drawPlan plan ∅ >>= fun cache => (simulateQ SecTransfer.shared p).run' cache] := by
  rw [← SecBlindGame.readPlan_couples plan ∅ fresh (fun _ => p)]
  exact SecTransfer.shared_ext _ _ fun h => congrArg (fun c : ProbComp α => 𝒮[c])
    (fixed_readPlan_discard h plan ∅ p).symm

theorem unpack_low (x : BitVec 256) : unpackNode (x.extractLsb' 0 128) = loNode x := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  all_goals
    simp only [unpackNode, loNode, BitVec.getLsbD_extractLsb', hi]
    have h0 : i < 128 := by omega
    have h1 : 64 + i < 128 := by omega
    simp only [Nat.zero_add, h0, h1, Bool.true_and, decide_true]

theorem unpack_high (x : BitVec 256) : unpackNode (x.extractLsb' 128 128) = hiNode x := by
  apply Prod.ext <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  all_goals
    simp only [unpackNode, hiNode, BitVec.getLsbD_extractLsb', hi]
    have h0 : i < 128 := by omega
    have h1 : 64 + i < 128 := by omega
    simp only [Nat.zero_add, h0, h1, Bool.true_and, decide_true, ← Nat.add_assoc,
      show (128 : Nat) + 64 = 192 by decide]

private theorem lo_append (a b : BitVec 128) : loNode (a ++ b) = unpackNode b := by
  rw [← unpack_low, BitVec.extractLsb'_append_eq_right]

private theorem hi_append (a b : BitVec 128) : hiNode (a ++ b) = unpackNode a := by
  rw [← unpack_high, BitVec.extractLsb'_append_eq_left]

/-- The private PRF pairs and the public requests whose inputs match the
    planted labels evaluate to the specified planted row. -/
structure InstalledCircuit (h : Hash) (sk : SecretKey) (g hi : BlindCore.Table Address) : Prop where
  privateRow : ∀ kind layer pair tree, h (reqPrfSecret kind layer pair tree (skSeed sk)) =
    g (SecBlindGame.secretAddress kind layer pair tree true) ++
      g (SecBlindGame.secretAddress kind layer pair tree false)
  publicRow : ∀ q f, SecBlindGame.decodeFrame q = some f → f.Matches g →
    h q = hi f.site ++ g f.site

theorem InstalledCircuit.node {h sk g hi} (installed : InstalledCircuit h sk g hi)
    {q : Query} {f : Frame Address} (decoded : SecBlindGame.decodeFrame q = some f)
    (inputs : f.Matches g) : loNode (h q) = unpackNode (g f.site) := by
  rw [installed.publicRow q f decoded inputs, lo_append]

private theorem single_input (g : BlindCore.Table Address) (site input : Address) (x : Node)
    (good : x = unpackNode (g input)) : (Frame.mk site [(input, packNode x)]).Matches g := by
  intro p hp
  rcases List.mem_singleton.mp hp with rfl
  rw [good, packNode_unpackNode]

theorem installed_chain {h sk g hi} (installed : InstalledCircuit h sk g hi)
    (l leaf : Nat) (hl : l < 256) (hf : leaf < 256) (tree : BitVec 64) (c : Fin 21)
    (s : Nat) (hs : s ≤ digitMax c) :
    Extraction.chainNode h sk l leaf tree c s = unpackNode (g (SecBlindGame.chainAt l leaf c.val s tree)) := by
  induction s with
  | zero =>
    have eq : leaf * 16 + c.val / 2 = 16 * leaf + c.val / 2 := by omega
    simp only [Extraction.chainNode, wotsChainF, wotsSecretF, SecBlindGame.chainAt, if_true,
      eq, installed.privateRow, lo_append, hi_append]
    by_cases hz : c.val % 2 = 0
    · simp [hz]
    · have hp : c.val % 2 = 1 := by omega
      simp [hp]
  | succ s ih =>
    have hd : digitMax c ≤ 127 := by unfold digitMax; split <;> decide
    have hc : c.val < 256 := c.isLt.trans (by decide)
    have ht : s < 65536 := by omega
    let node := Extraction.chainNode h sk l leaf tree c s
    let input := SecBlindGame.chainAt l leaf c.val s tree
    let site := SecBlindGame.wotsAt l leaf c.val s tree
    have decode :
        SecBlindGame.decodeFrame (reqWotsChain l leaf c.val s tree node) =
          some ⟨site, [(input, packNode node)]⟩ :=
      SecBlindGame.decode_wotsChain l leaf c.val s hl hf hc ht tree node
    rw [Extraction.chainNode_succ, installed.node decode
      (single_input g site input node (ih (Nat.le_of_succ_le hs)))]
    simp [site, SecBlindGame.chainAt]

theorem installed_forsSecret {h sk g hi} (installed : InstalledCircuit h sk g hi)
    (tree : BitVec 64) (k : Fin 9) (i : Nat) :
    forsSecretF h sk tree k i = unpackNode (g (SecBlindGame.forsSecretAt k.val i tree)) := by
  simp only [forsSecretF, SecBlindGame.forsSecretAt, installed.privateRow, lo_append, hi_append]
  by_cases hz : i % 2 = 0
  · simp [hz]
  · have hp : i % 2 = 1 := by omega
    simp [hp]

theorem installed_wotsLeaf {h sk g hi} (installed : InstalledCircuit h sk g hi)
    (l leaf : Nat) (hl : l < 256) (hf : leaf < 256) (tree : BitVec 64) :
    wotsLeafPkF h sk l tree leaf = unpackNode (g (SecBlindGame.xmssLeafAt l leaf tree)) := by
  let ends := fun c : Fin 21 => Extraction.chainNode h sk l leaf tree c (digitMax c)
  have decoded := SecBlindGame.decode_wotsCompress l leaf hl hf tree ends
  change loNode (h (reqWotsCompress l leaf tree ends)) = _
  apply installed.node decoded
  intro p hp
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp
  have eq := installed_chain installed l leaf hl hf tree c (digitMax c) le_rfl
  have pos : digitMax c ≠ 0 := by unfold digitMax; split <;> decide
  simpa only [ends, SecBlindGame.chainAt, if_neg pos, packNode_unpackNode] using
    (congrArg packNode eq).symm

theorem installed_forsLeaf {h sk g hi} (installed : InstalledCircuit h sk g hi)
    (tree : BitVec 64) (k : Fin 9) (i : Nat) (hi' : i < 65536) :
    forsLeafPkF h sk tree k i = unpackNode (g (SecBlindGame.forsLeafAt k.val i tree)) := by
  let x := forsSecretF h sk tree k i
  let site := SecBlindGame.forsLeafAt k.val i tree
  let input := SecBlindGame.forsSecretAt k.val i tree
  have decoded :
      SecBlindGame.decodeFrame (reqForsLeaf k.val i tree x) = some ⟨site, [(input, packNode x)]⟩ :=
    SecBlindGame.decode_forsLeaf k.val i (k.isLt.trans (by decide)) hi' tree x
  exact installed.node decoded (single_input g site input x (installed_forsSecret installed tree k i))

def xmssSite (l : Nat) (tree : BitVec 64) (height i : Nat) : Address :=
  if height = 0 then SecBlindGame.xmssLeafAt l i tree else SecBlindGame.xmssAt l height i tree

def forsSite (k : Nat) (tree : BitVec 64) (height i : Nat) : Address :=
  if height = 0 then SecBlindGame.forsLeafAt k i tree else SecBlindGame.forsAt k height i tree

private theorem double_input (g : BlindCore.Table Address) (site left right : Address) :
    (Frame.mk site [(left, packNode (unpackNode (g left))),
      (right, packNode (unpackNode (g right)))]).Matches g := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · simp only [packNode_unpackNode]
  · rcases List.mem_singleton.mp hp with rfl
    simp only [packNode_unpackNode]

private theorem merkle_labels (max : Nat) (values : Nat → Nat → Node)
    (combine : Nat → Nat → Node → Node → Node) (leaves : Nat → Node)
    (leaf : ∀ i < 2 ^ max, leaves i = values 0 i)
    (branch : ∀ d i, d + 1 ≤ max → i < 2 ^ (max - (d + 1)) →
      combine (d + 1) i (values d (2 * i)) (values d (2 * i + 1)) = values (d + 1) i)
    (d i : Nat) (hd : d ≤ max) (hi : i < 2 ^ (max - d)) :
    merkleNodeF combine leaves d i = values d i := by
  induction d generalizing i with
  | zero => exact leaf i hi
  | succ d ih =>
    have hx : max - d = (max - (d + 1)) + 1 := by omega
    have left : 2 * i < 2 ^ (max - d) := by rw [hx, pow_succ]; omega
    have right : 2 * i + 1 < 2 ^ (max - d) := by rw [hx, pow_succ]; omega
    simpa only [merkleNodeF, ih (2 * i) (Nat.le_of_succ_le hd) left,
      ih (2 * i + 1) (Nat.le_of_succ_le hd) right] using branch d i hd hi

theorem installed_xmss {h sk g hi} (installed : InstalledCircuit h sk g hi)
    (l : Nat) (hl : l < 256) (tree : BitVec 64) (height i : Nat)
    (hh : height ≤ 8) (hi' : i < 2 ^ (8 - height)) :
    merkleNodeF (xmssCombineF h l tree) (wotsLeafPkF h sk l tree) height i =
      unpackNode (g (xmssSite l tree height i)) := by
  apply merkle_labels 8 (fun d j => unpackNode (g (xmssSite l tree d j))) _ _ _ _ height i hh hi'
  · intro j hj
    exact installed_wotsLeaf installed l j hl hj tree
  · intro d j hd hj
    let left := xmssSite l tree d (2 * j)
    let right := xmssSite l tree d (2 * j + 1)
    let site := SecBlindGame.xmssAt l (d + 1) j tree
    have hpos : j < 256 := hj.trans_le (pow_le_pow_right' (by decide : 1 ≤ (2 : Nat))
      (show 8 - (d + 1) ≤ 8 by omega))
    have decoded := SecBlindGame.decode_xmssNode l (d + 1) j hl (by omega) (by omega)
      hpos tree (unpackNode (g left)) (unpackNode (g right))
    have decoded' :
        SecBlindGame.decodeFrame (reqXmssNode l (d + 1) j tree (unpackNode (g left)) (unpackNode (g right))) =
          some ⟨site, [(left, packNode (unpackNode (g left))),
            (right, packNode (unpackNode (g right))) ]⟩ := by
      simpa only [site, left, right, xmssSite, show d + 1 = 1 ↔ d = 0 by omega, Nat.add_sub_cancel]
        using decoded
    simpa only [site, left, right, xmssCombineF, xmssSite, Nat.succ_ne_zero, if_false] using
      installed.node decoded' (double_input g site left right)

theorem installed_fors {h sk g hi} (installed : InstalledCircuit h sk g hi)
    (tree : BitVec 64) (k : Fin 9) (height i : Nat)
    (hh : height ≤ 16) (hi' : i < 2 ^ (16 - height)) :
    merkleNodeF (forsCombineF h tree k) (forsLeafPkF h sk tree k) height i =
      unpackNode (g (forsSite k.val tree height i)) := by
  apply merkle_labels 16 (fun d j => unpackNode (g (forsSite k.val tree d j))) _ _ _ _ height i hh hi'
  · intro j hj
    exact installed_forsLeaf installed tree k j hj
  · intro d j hd hj
    let left := forsSite k.val tree d (2 * j)
    let right := forsSite k.val tree d (2 * j + 1)
    let site := SecBlindGame.forsAt k.val (d + 1) j tree
    have hpos : j < 65536 := hj.trans_le (pow_le_pow_right' (by decide : 1 ≤ (2 : Nat))
      (show 16 - (d + 1) ≤ 16 by omega))
    have decoded := SecBlindGame.decode_forsNode k.val (d + 1) j (k.isLt.trans (by decide))
      (by omega) (by omega) hpos tree (unpackNode (g left)) (unpackNode (g right))
    have decoded' :
        SecBlindGame.decodeFrame (reqForsNode k.val (d + 1) j tree (unpackNode (g left)) (unpackNode (g right))) =
          some ⟨site, [(left, packNode (unpackNode (g left))),
            (right, packNode (unpackNode (g right))) ]⟩ := by
      simpa only [site, left, right, forsSite, show d + 1 = 1 ↔ d = 0 by omega, Nat.add_sub_cancel]
        using decoded
    simpa only [site, left, right, forsCombineF, forsSite, Nat.succ_ne_zero, if_false] using
      installed.node decoded' (double_input g site left right)

theorem installed_keygen {h sk g hi} (installed : InstalledCircuit h sk g hi) :
    evalWithAnswerFn g SecBlindGame.keygenReceipt = v1KeygenF h sk := by
  have root := installed_xmss installed 4 (by decide) 0#64 8 0 (by decide) (by decide)
  rw [SecBlindGame.eval_keygenReceipt, v1KeygenF, xmssRootF, root]
  exact (packNode_unpackNode _).symm

theorem installed_forsRoot {h sk g hi} (installed : InstalledCircuit h sk g hi)
    (tree : BitVec 64) : forsRootF h sk tree = unpackNode (g (SecBlindGame.forsCompressAt tree)) := by
  let roots (k : Fin 9) := Extraction.honestForsRoots h sk tree k
  have decoded := SecBlindGame.decode_forsCompress tree roots
  change loNode (h (reqForsCompress tree roots)) = _
  apply installed.node decoded
  intro p hp
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
  have eq := installed_fors installed tree k 16 0 (by decide) (by decide)
  simpa only [roots, Extraction.honestForsRoots, forsSite, Nat.reduceEqDiff, if_false,
    packNode_unpackNode] using (congrArg packNode eq).symm

private theorem sibling_bound (m d i : Nat) (hd : d < m) (hi : i < 2 ^ m) :
    (i / 2 ^ d) ^^^ 1 < 2 ^ (m - d) := by
  apply Nat.xor_lt_two_pow
  · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hd.le]
    exact hi
  · have h : 2 ^ 1 ≤ 2 ^ (m - d) :=
      pow_le_pow_right' (by decide : 1 ≤ (2 : Nat)) (by omega)
    omega

theorem installed_forsReceipt {h sk g hi} (installed : InstalledCircuit h sk g hi)
    (tree : BitVec 64) (k : Fin 9) (i : Nat) (hi' : i < 65536) :
    evalWithAnswerFn g (SecBlindGame.forsReceipt tree k i) = Extraction.honestForsTree h sk tree k i := by
  rw [SecBlindGame.eval_forsReceipt]
  unfold Extraction.honestForsTree
  congr
  · exact (installed_forsSecret installed tree k i).symm
  · funext d
    change unpackNode (g (forsSite k.val tree d.val ((i / 2 ^ d.val) ^^^ 1))) = _
    exact (installed_fors installed tree k d.val _ d.isLt.le (sibling_bound 16 d.val i d.isLt hi')).symm

theorem leafAt_lt (tree : BitVec 64) (l : Nat) : Extraction.leafAt tree l < 256 := by
  unfold Extraction.leafAt
  rw [BitVec.toNat_and]
  exact Nat.and_lt_two_pow _ (show (255#64).toNat < 2 ^ 8 by decide)

theorem forsIndex_lt (digest : BitVec 256) (k : Fin 9) :
    (parseDigest digest).2 k < 65536 :=
  (digest.extractLsb' (64 + 16 * k.val) 16).isLt

theorem installed_layerReceipt {h sk g hi} (installed : InstalledCircuit h sk g hi)
    (tree : BitVec 64) (l : Fin 5) (grind : BitVec 16 × Node) :
    let leaf := Extraction.leafAt tree l.val
    let taddr := Extraction.treeAt tree (l.val + 1)
    evalWithAnswerFn g (SecBlindGame.layerReceipt tree l grind) = Extraction.honestLayer h sk l taddr leaf grind := by
  rw [SecBlindGame.eval_layerReceipt]
  unfold Extraction.honestLayer
  let t := Extraction.treeAt tree (l.val + 1)
  let leaf := Extraction.leafAt tree l.val
  have hl : l.val < 256 := l.isLt.trans (by decide)
  have hleaf : leaf < 256 := leafAt_lt tree l.val
  congr
  · funext c
    exact (installed_chain installed l.val leaf hl hleaf t c _
      (Digits.extractDigit_le_max grind.2.1 grind.2.2 c)).symm
  · funext d
    change unpackNode (g (xmssSite l.val t d.val ((leaf / 2 ^ d.val) ^^^ 1))) = _
    exact (installed_xmss installed l.val hl t d.val _ d.isLt.le
      (sibling_bound 8 d.val leaf d.isLt hleaf)).symm

private theorem tree_recombine (x : BitVec 64) :
    ((x >>> 8) <<< 8) ||| (x &&& 255#64) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have mask : (255#64).getLsbD i = decide (i < 8) := by
    change (BitVec.ofNat 64 (2 ^ 8 - 1)).getLsbD i = _
    rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    simp [hi]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_and, mask, hi, decide_true, Bool.true_and]
  by_cases hb : i < 8
  · simp [hb]
  · simp [hb, show 8 + (i - 8) = i by omega]

theorem installed_child {h sk g hi} (installed : InstalledCircuit h sk g hi)
    (tree : BitVec 64) (l : Fin 5) :
    Extraction.childAt h sk tree l.val = unpackNode (g (SecBlindGame.grindChild l.val
      (Extraction.leafAt tree l.val) (Extraction.treeAt tree (l.val + 1)))) := by
  have low : BitVec.ofNat 64 (Extraction.leafAt tree l.val) =
      Extraction.treeAt tree l.val &&& 255#64 := by
    unfold Extraction.leafAt
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]
  unfold SecBlindGame.grindChild Extraction.childAt
  rw [Extraction.treeAt_succ, low, tree_recombine]
  by_cases h0 : l.val = 0
  · rw [if_pos h0, if_pos h0, h0]
    simpa [Extraction.treeAt] using installed_forsRoot installed tree
  · rw [if_neg h0, if_neg h0]
    unfold xmssRootF
    have hl : l.val - 1 < 256 := by have hm := l.isLt; omega
    exact installed_xmss installed (l.val - 1) hl (Extraction.treeAt tree l.val) 8 0
      (by decide) (by decide)

abbrev grindValid (x : BitVec 256) : Prop :=
  let d := loNode x
  digitSum d.1 d.2 = TARGET_SUM

/-- Every answer through the last counter belongs to the canonical wire.
    The prefix either succeeds there or exhausts the counter space. -/
structure InstalledPrefix (h : Hash) (l leaf : Nat) (tree : BitVec 64) (child : Node)
    (pre : BlindCore.GrindPrefix) : Prop where
  answers : ∀ c : BitVec 16, c.toNat ≤ pre.last.toNat →
    h (reqWotsGrind l leaf c.toNat tree child) = pre.answer c
  failures : ∀ c : BitVec 16, c.toNat < pre.last.toNat → ¬ grindValid (pre.answer c)
  exhausted : ¬ grindValid (pre.answer pre.last) → pre.last.toNat = 65535

theorem grind_of_prefix (h : Hash) (l leaf : Nat) (tree : BitVec 64) (child : Node)
    (pre : BlindCore.GrindPrefix) (installed : InstalledPrefix h l leaf tree child pre) :
    grindCtrF h l leaf tree child =
      if grindValid (pre.answer pre.last) then
        some (pre.last, loNode (pre.answer pre.last)) else none := by
  classical
  have fails (c : Nat) (hc : c < pre.last.toNat) :
      ¬ grindValid (h (reqWotsGrind l leaf c tree child)) := by
    let ctr := BitVec.ofNat 16 c
    have ht : ctr.toNat = c := by
      simp only [ctr, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (hc.trans pre.last.isLt)
    have ans := installed.answers ctr (by rw [ht]; exact hc.le)
    rw [ht] at ans
    rw [ans]
    exact installed.failures ctr (by rwa [ht])
  have last := installed.answers pre.last le_rfl
  by_cases good : grindValid (pre.answer pre.last)
  · rw [if_pos good]
    cases he : grindCtrF h l leaf tree child with
    | none =>
      have noLast := (grindCtrF_none_iff h l leaf tree child).mp he pre.last.toNat pre.last.isLt
      exact (noLast (by simpa only [grindValid, last] using good)).elim
    | some ans =>
      obtain ⟨ctr, d⟩ := ans
      obtain ⟨hout, hvalid, minimal⟩ := grindCtrF_spec he
      have eq : ctr.toNat = pre.last.toNat := by
        apply le_antisymm
        · by_contra! hlt
          exact (minimal _ hlt) (by simpa only [last] using good)
        · by_contra! hlt
          exact fails _ hlt (by simpa only [grindValid, hout] using hvalid)
      have ctr_eq : ctr = pre.last := BitVec.eq_of_toNat_eq eq
      subst ctr
      rw [last] at hout
      rw [hout]
  · rw [if_neg good]
    apply (grindCtrF_none_iff h l leaf tree child).mpr
    intro c hc
    have exhaust := installed.exhausted good
    by_cases hlt : c < pre.last.toNat
    · exact fails c hlt
    · have eq : c = pre.last.toNat := by omega
      rw [eq, last]
      exact good

private def counterHash (answers : BitVec 16 → BitVec 256) : Hash :=
  fun q => answers ((word0Of q).extractLsb' 32 16)

private theorem counterHash_eq (answers : BitVec 16 → BitVec 256) (c : Nat) :
    counterHash answers (reqWotsGrind 0 0 c 0#64 (0#64, 0#64)) =
      answers (BitVec.ofNat 16 c) := by
  have header : word0Of (reqWotsGrind 0 0 c 0#64 (0#64, 0#64)) = w0Hdr 0 3 0 0 0 c :=
    word0Of_qBlock1 ..
  unfold counterHash
  rw [header]
  apply congrArg answers
  apply BitVec.eq_of_toNat_eq
  simp only [w0Hdr, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- Read the first successful counter from a table of independent grind
    answers. The target is used by the residual binding test. -/
def selectPrefix (answers : BitVec 16 → BitVec 256) : BlindCore.GrindPrefix :=
  match grindCtrF (counterHash answers) 0 0 0#64 (0#64, 0#64) with
  | none => ⟨answers, 65535, Spec.packNode (loNode (answers 65535))⟩
  | some (ctr, digest) => ⟨answers, ctr, Spec.packNode digest⟩

theorem selectPrefix_installed (answers : BitVec 16 → BitVec 256) (h : Hash)
    (l leaf : Nat) (tree : BitVec 64) (child : Node)
    (wires : ∀ c : BitVec 16, c.toNat ≤ (selectPrefix answers).last.toNat →
      h (reqWotsGrind l leaf c.toNat tree child) = answers c) :
    InstalledPrefix h l leaf tree child (selectPrefix answers) := by
  have hc (c : BitVec 16) :
      counterHash answers (reqWotsGrind 0 0 c.toNat 0#64 (0#64, 0#64)) = answers c := by
    rw [counterHash_eq]
    apply congrArg answers
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt c.isLt]
  cases search : grindCtrF (counterHash answers) 0 0 0#64 (0#64, 0#64) with
  | none =>
    simp only [selectPrefix, search] at wires ⊢
    refine ⟨wires, ?_, fun _ => rfl⟩
    intro c _
    have failed := (grindCtrF_none_iff _ _ _ _ _).mp search c.toNat c.isLt
    simpa only [grindValid, hc] using failed
  | some result =>
    obtain ⟨ctr, digest⟩ := result
    obtain ⟨answer, good, minimal⟩ := grindCtrF_spec search
    simp only [selectPrefix, search] at wires ⊢
    refine ⟨wires, ?_, ?_⟩
    · intro c hlt
      simpa only [grindValid, hc] using minimal c.toNat hlt
    · intro failed
      rw [hc] at answer
      exact (failed (by simpa only [grindValid, answer] using good)).elim

theorem selectPrefix_target (answers : BitVec 16 → BitVec 256) :
    (selectPrefix answers).target = ((selectPrefix answers).answer
      (selectPrefix answers).last).extractLsb' 0 128 := by
  cases search : grindCtrF (counterHash answers) 0 0 0#64 (0#64, 0#64) with
  | none =>
    simp only [selectPrefix, search, ← unpack_low, packNode_unpackNode]
  | some result =>
    obtain ⟨ctr, digest⟩ := result
    obtain ⟨answer, _, _⟩ := grindCtrF_spec search
    rw [counterHash_eq, show BitVec.ofNat 16 ctr.toNat = ctr by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ctr.isLt]] at answer
    simp only [selectPrefix, search, ← answer, ← unpack_low, packNode_unpackNode]

section FixedReceipts

open SecBlindGame (ReceiptSpec State receiptOracle)
open BlindCore (Table)

/-- Honest disclosures read the installed low labels and synchronize the
    visible record with the monitor's record. -/
theorem receipt_run_fixed {α : Type} (low : Table Address) (residual : Hash)
    (p : OracleComp ReceiptSpec α) (s : State Address) (bad : Bool) :
    ∃ t : State Address, t.cache = s.cache ∧
      (SecBlindGame.Sound low s.seen → SecBlindGame.Sound low t.seen) ∧
      (simulateQ (BlindCore.fixedMonitor low residual) ((simulateQ receiptOracle p).run s)).run (s.seen, bad) =
        pure ((evalWithAnswerFn low p, t), t.seen, bad) := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x =>
    refine ⟨s, rfl, id, ?_⟩
    simp only [simulateQ_pure, StateT.run_pure, evalWithAnswerFn_pure]
  | query_bind q k ih =>
    let next := {s with seen := Function.update s.seen q (some (low q))}
    obtain ⟨t, hcache, sound, hrun⟩ := ih (low q) next
    refine ⟨t, hcache, fun previous => sound ?_, ?_⟩
    · intro d x read
      change Function.update s.seen q (some (low q)) d = some x at read
      by_cases same : d = q
      · subst d
        simpa only [Function.update_self, Option.some.injEq] using read.symm
      · rw [Function.update_of_ne same] at read
        exact previous d x read
    ·
      rw [run_simulateQ_query_bind, simulateQ_bind, StateT.run_bind]
      have hhead : (simulateQ (BlindCore.fixedMonitor low residual) ((receiptOracle q).run s)).run (s.seen, bad) =
          pure ((low q, next), next.seen, bad) := by
        simp only [receiptOracle, StateT.run, SecBlindGame.disclose, simulateQ_bind, simulateQ_spec_query,
          BlindCore.fixedMonitor, BlindCore.records]
        rfl
      rw [hhead, pure_bind]
      exact hrun

end FixedReceipts

section OrdinaryPlanting

variable {D : Type}

/-- A correct wire decoder makes the fixed monitor's reference hash equal
to the hash obtained by programming the circuit's canonical requests.
Input labels can index the halves of programmed words separately. -/
theorem referenceHash_eq_programmed {S : Type} (E : Finset Query) (C : SecPlanting.Circuit S E)
    (words : SecPlanting.Words S) (base : SecPlanting.Words E)
    (low high : BlindCore.Table D) (decode : Query → Option (Frame D))
    (outside : ∀ q, q ∉ E → decode q = none)
    (lookup : ∀ q : E, (∃ i, C.request words i = some q) ↔
      ∃ frame, decode q.val = some frame ∧ frame.Matches low)
    (labels : ∀ (q : E) i frame, C.request words i = some q → decode q.val = some frame →
      words i = high frame.site ++ low frame.site) :
    SecBlindGame.reference decode low high (SecTransfer.extend E ∅ base) =
      SecTransfer.extend E ∅ (C.overlay words base) := by
  classical
  let residual := SecTransfer.extend E ∅ base
  funext q
  by_cases mem : q ∈ E
  · let r : E := ⟨q, mem⟩
    have hr : residual q = base r := by
      simp only [residual, SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_pos mem, r]
    have ho : SecTransfer.extend E ∅ (C.overlay words base) q = C.overlay words base r := by
      simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_pos mem, r]
    change SecBlindGame.reference decode low high residual q = _
    rw [ho, SecBlindGame.reference]
    cases hd : decode q with
    | none =>
      change residual q = C.overlay words base r
      rw [hr]
      symm
      apply C.overlay_off
      intro i h
      obtain ⟨frame, hf, _⟩ := (lookup r).mp ⟨i, h⟩
      rw [show r.val = q by rfl, hd] at hf
      cases hf
    | some frame =>
      change (if frame.Matches low then high frame.site ++ low frame.site else residual q) =
        C.overlay words base r
      by_cases hit : frame.Matches low
      · obtain ⟨i, hi⟩ := (lookup r).mpr ⟨frame, hd, hit⟩
        rw [if_pos hit, C.overlay_at hi, labels r i frame hi hd]
      · rw [if_neg hit, hr]
        symm
        apply C.overlay_off
        intro i h
        obtain ⟨f, hf, known⟩ := (lookup r).mp ⟨i, h⟩
        have eq : frame = f := Option.some.inj (hd.symm.trans hf)
        subst f
        exact hit known
  · simp only [SecBlindGame.reference, outside q mem, SecTransfer.extend, QueryCache.empty_apply,
      Option.getD_none, dif_neg mem]

/-- Local conditions for selecting each canonical request from its
decoded input frame. -/
structure DecoderLaw (E : Finset Query) (decode : Query → Option (Frame D))
    (rank : D → Nat) (low : SecPlanting.Words D → BlindCore.Table D) : Prop where
  causal : ∀ (g g' : SecPlanting.Words D) (q : E) (frame : Frame D),
    decode q.val = some frame → (∀ d, rank d < rank frame.site → g d = g' d) →
    (frame.Matches (low g) ↔ frame.Matches (low g'))
  unique : ∀ (g : SecPlanting.Words D) (q r : E) (f f' : Frame D),
    decode q.val = some f → decode r.val = some f' → f.site = f'.site →
    f.Matches (low g) → f'.Matches (low g) → q = r

private def Selects (decode : Query → Option (Frame D)) (low : BlindCore.Table D)
    (d : D) (q : Query) : Prop :=
  ∃ frame, decode q = some frame ∧ frame.site = d ∧ frame.Matches low

private noncomputable def chooseRequest {R : Type} (P : R → Prop) : Option R := by
  classical
  exact if h : ∃ q, P q then some (Classical.choose h) else none

private theorem chooseRequest_spec {R : Type} {P : R → Prop} {q : R} :
    chooseRequest P = some q → P q := by
  unfold chooseRequest
  split
  · rename_i h
    intro eq
    exact Option.some.inj eq ▸ Classical.choose_spec h
  · intro eq
    cases eq

private theorem chooseRequest_of_unique {R : Type} {P : R → Prop} {q : R}
    (hit : P q) (uniq : ∀ r, P r → r = q) : chooseRequest P = some q := by
  unfold chooseRequest
  rw [dif_pos ⟨q, hit⟩, uniq _ (Classical.choose_spec ⟨q, hit⟩)]

/-- Select the request whose payload consists of the canonical input
labels at its decoded address. -/
noncomputable def circuitOfDecoder (E : Finset Query) (decode : Query → Option (Frame D))
    (rank : D → Nat) (low : SecPlanting.Words D → BlindCore.Table D)
    (law : DecoderLaw E decode rank low) : SecPlanting.Circuit D E where
  rank := rank
  request := fun g d => chooseRequest (fun q : E => Selects decode (low g) d q.val)
  causal := by
    intro g g' d eq
    congr 1
    funext q
    apply propext
    constructor
    · rintro ⟨frame, hf, rfl, hm⟩
      exact ⟨frame, hf, rfl, (law.causal g g' q frame hf eq).mp hm⟩
    · rintro ⟨frame, hf, rfl, hm⟩
      exact ⟨frame, hf, rfl, (law.causal g g' q frame hf eq).mpr hm⟩
  unique := by
    intro g g' d e q h₁ h₂
    obtain ⟨f, hf, hd, _⟩ := chooseRequest_spec h₁
    obtain ⟨f', hf', he, _⟩ := chooseRequest_spec h₂
    have eq := Option.some.inj (hf.symm.trans hf')
    exact hd.symm.trans (eq ▸ he)

theorem circuitOfDecoder_lookup (E : Finset Query) (decode : Query → Option (Frame D))
    (rank : D → Nat) (low : SecPlanting.Words D → BlindCore.Table D)
    (law : DecoderLaw E decode rank low) (g : SecPlanting.Words D) (q : E) :
    (∃ i, (circuitOfDecoder E decode rank low law).request g i = some q) ↔
      ∃ frame, decode q.val = some frame ∧ frame.Matches (low g) := by
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨frame, hf, _, hit⟩ := chooseRequest_spec hd
    exact ⟨frame, hf, hit⟩
  · rintro ⟨frame, hf, hit⟩
    refine ⟨frame.site, chooseRequest_of_unique ⟨frame, hf, rfl, hit⟩ ?_⟩
    rintro r ⟨other, ho, same, matched⟩
    exact law.unique g r q other frame ho hf same matched hit

theorem circuitOfDecoder_output (E : Finset Query) (decode : Query → Option (Frame D))
    (rank : D → Nat) (low : SecPlanting.Words D → BlindCore.Table D)
    (law : DecoderLaw E decode rank low) (g : SecPlanting.Words D) (q : E) (i : D)
    (frame : Frame D) (read : (circuitOfDecoder E decode rank low law).request g i = some q)
    (decoded : decode q.val = some frame) : i = frame.site := by
  obtain ⟨f, hf, he, _⟩ := chooseRequest_spec read
  rw [Option.some.inj (hf.symm.trans decoded)] at he
  exact he.symm

end OrdinaryPlanting

def lowLabels (overrides : Address → Option (BitVec 128))
    (words : SecPlanting.Words Address) : BlindCore.Table Address :=
  fun i => (overrides i).getD ((words i).extractLsb' 0 128)

def highLabels (words : SecPlanting.Words Address) : BlindCore.Table Address :=
  fun i => (words i).extractLsb' 128 128

private theorem ordinaryDecoderLaw (E : Finset Query) (overrides : Address → Option (BitVec 128)) :
    DecoderLaw E SecBlindGame.decodeFrame SecBlindGame.labelRank (lowLabels overrides) := by
  constructor
  · intro g g' q frame decoded lower
    have same (p : Address × BitVec 128) (mem : p ∈ frame.inputs) :
        lowLabels overrides g p.1 = lowLabels overrides g' p.1 := by
      rw [lowLabels, lowLabels, lower p.1 (SecBlindGame.decodeFrame_rank q.val frame decoded p mem)]
    constructor
    · intro matched p hp
      exact (same p hp).symm.trans (matched p hp)
    · intro matched p hp
      exact (same p hp).trans (matched p hp)
  · intro g q r f f' hq hr same left right
    exact Subtype.ext (SecBlindGame.decodeFrame_unique _ q.val r.val f f' hq hr same left right)

noncomputable def ordinaryCircuit (E : Finset Query) (overrides : Address → Option (BitVec 128)) :
    SecPlanting.Circuit Address E :=
  circuitOfDecoder E SecBlindGame.decodeFrame SecBlindGame.labelRank (lowLabels overrides)
    (ordinaryDecoderLaw E overrides)

/-- The private seed labels may be supplied separately from the public
    responses without changing the distribution of the planted public table. -/
theorem ordinaryReference_law (E : Finset Query) (all : SecPlanting.structuredQueries ⊆ E)
    (overrides : Address → Option (BitVec 128))
    (privateOnly : ∀ i, i.extractLsb' 0 2 = 0#2 → overrides i = none)
    {α : Type} (k : Hash → ProbComp α) :
    𝒮[($ᵗ SecPlanting.Words E) >>= fun base => k (SecTransfer.extend E ∅ base)] =
      𝒮[(do
        let rows ← $ᵗ SecPlanting.Words Address
        let base ← $ᵗ SecPlanting.Words E
        k (SecBlindGame.reference SecBlindGame.decodeFrame (lowLabels overrides rows)
          (highLabels rows) (SecTransfer.extend E ∅ base)))] := by
  let C := ordinaryCircuit E overrides
  rw [C.overlay_draw_bind (fun base => k (SecTransfer.extend E ∅ base))]
  apply evalSPMF_bind_congr' _
  intro rows
  apply evalSPMF_bind_congr' _
  intro base
  apply congrArg (fun h => 𝒮[k h])
  symm
  refine referenceHash_eq_programmed E C rows base _ _ _ ?_ ?_ ?_
  · intro q outside
    cases hd : SecBlindGame.decodeFrame q with
    | none => rfl
    | some frame =>
      exact (outside (all ((SecPlanting.mem_structuredQueries q).mpr
        (SecBlindGame.decodeFrame_bounded q frame hd)))).elim
  · exact circuitOfDecoder_lookup E _ _ _ (ordinaryDecoderLaw E overrides) rows
  · intro q i frame read decoded
    have site := circuitOfDecoder_output E _ _ _ (ordinaryDecoderLaw E overrides) rows q i frame read decoded
    subst i
    rw [lowLabels, highLabels, privateOnly _ (SecBlindGame.decodeFrame_domain decoded).2.2, Option.getD_none]
    exact (BlindCore.splitAnswer.symm_apply_apply (rows frame.site)).symm

def seedCoordinate (a : Address) : SecPlanting.SeedSite × Bool :=
  ((a.extractLsb' 8 48, a.extractLsb' 64 64), a.getLsbD 63)

private def seedAddress (i : SecPlanting.SeedSite × Bool) : Address :=
  SecBlindGame.address ((if i.2 then 128#8 else 0#8) ++ (i.1.1 ++ 1#8)) i.1.2

def lowCoordinate (a : Address) : (SecPlanting.SeedSite × Bool) ⊕ Address :=
  let i := seedCoordinate a
  if a.extractLsb' 0 2 = 1#2 ∧ seedAddress i = a then .inl i else .inr a

/-- Every visible label reads a different low-half coordinate. -/
theorem lowCoordinate_injective : Function.Injective lowCoordinate := by
  intro a b eq
  unfold lowCoordinate at eq
  dsimp only at eq
  split at eq <;> split at eq
  · rename_i ha hb
    rw [← ha.2, ← hb.2, Sum.inl.inj eq]
  · cases eq
  · cases eq
  · exact Sum.inr.inj eq

def seedOverride (seeds : SecPlanting.Words SecPlanting.SeedSite) (a : Address) : Option (BitVec 128) :=
  match lowCoordinate a with
  | .inl (i, side) => some (if side then (seeds i).extractLsb' 128 128 else (seeds i).extractLsb' 0 128)
  | .inr _ => none

private theorem seedOverride_public (seeds : SecPlanting.Words SecPlanting.SeedSite)
    (a : Address) (tag : a.extractLsb' 0 2 = 0#2) : seedOverride seeds a = none := by
  simp [seedOverride, lowCoordinate, tag]

private theorem secretHeader_lt (kind layer pair : Nat) :
    (w0PrfSecret kind layer pair).toNat < 2 ^ 56 := by
  simp only [w0PrfSecret, BitVec.toNat_ofNat]
  omega

theorem seedOverride_secret (seeds : SecPlanting.Words SecPlanting.SeedSite)
    (kind layer pair : Nat) (tree : BitVec 64) (side : Bool) :
    seedOverride seeds (SecBlindGame.secretAddress kind layer pair tree side) =
      some (if side then (seeds (SecPlanting.seedSite kind layer pair tree)).extractLsb' 128 128
        else (seeds (SecPlanting.seedSite kind layer pair tree)).extractLsb' 0 128) := by
  let hdr := w0PrfSecret kind layer pair
  let mask : BitVec 64 := if side then 1#64 <<< 63 else 0#64
  let addr := SecBlindGame.address (hdr ||| mask) tree
  have headerTag : hdr.extractLsb' 0 2 = 1#2 := by
    apply BitVec.eq_of_toNat_eq
    simp only [hdr, w0PrfSecret, BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofNat]
    omega
  have pairIndex : hdr.extractLsb' 8 48 = (SecPlanting.seedSite kind layer pair tree).1 := by
    apply BitVec.eq_of_toNat_eq
    simp only [hdr, w0PrfSecret, SecPlanting.seedSite, BitVec.extractLsb'_toNat,
      BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  have maskTag : mask.extractLsb' 0 2 = 0#2 := by cases side <;> decide
  have maskIndex : mask.extractLsb' 8 48 = 0#48 := by cases side <;> decide
  have maskSide : mask.getLsbD 63 = side := by cases side <;> decide
  have hdrSide : hdr.getLsbD 63 = false :=
    Nat.testBit_lt_two_pow ((secretHeader_lt kind layer pair).trans (by decide))
  have tag : addr.extractLsb' 0 2 = 1#2 := by
    simp only [addr, SecBlindGame.address,
      BitVec.extractLsb'_append_eq_of_add_le (by decide : 0 + 2 ≤ 64),
      BitVec.extractLsb'_or, maskTag, headerTag, BitVec.or_zero]
  have index : addr.extractLsb' 8 48 = (SecPlanting.seedSite kind layer pair tree).1 := by
    simp only [addr, SecBlindGame.address,
      BitVec.extractLsb'_append_eq_of_add_le (by decide : 8 + 48 ≤ 64),
      BitVec.extractLsb'_or, maskIndex, pairIndex, BitVec.or_zero]
  have t : addr.extractLsb' 64 64 = tree := by
    simp only [addr, SecBlindGame.address, BitVec.extractLsb'_append_eq_of_le (by decide : 64 ≤ 64),
      Nat.sub_self, BitVec.extractLsb'_eq_self]
  have s : addr.getLsbD 63 = side := by
    simp only [addr, SecBlindGame.address, BitVec.getLsbD_append, show (63 : Nat) < 64 by decide,
      if_true, BitVec.getLsbD_or, hdrSide, maskSide, Bool.false_or]
  have coord : seedCoordinate addr = (SecPlanting.seedSite kind layer pair tree, side) := by
    simp only [seedCoordinate, index, t, s, SecPlanting.seedSite]
  have appendNat {a b : Nat} (x : BitVec a) (y : BitVec b) :
      (x ++ y).toNat = x.toNat * 2 ^ b + y.toNat := by
    rw [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt y.isLt]
  have header : hdr = (0#8 ++ ((SecPlanting.seedSite kind layer pair tree).1 ++ 1#8)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [hdr, w0PrfSecret, SecPlanting.seedSite, appendNat,
      BitVec.toNat_ofNat]
    omega
  have fixed : seedAddress (seedCoordinate addr) = addr := by
    rw [coord, seedAddress]
    change SecBlindGame.address
      ((if side then 128#8 else 0#8) ++ ((SecPlanting.seedSite kind layer pair tree).1 ++ 1#8))
      tree = SecBlindGame.address (hdr ||| mask) tree
    rw [header]
    cases side
    · simp [mask]
    · simp only [mask, if_true, show (1#64 <<< 63) = (128#8 ++ 0#56) by decide]
      congr 1
      apply BitVec.eq_of_getLsbD_eq
      intro j _
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_zero]
      split <;> simp
  change seedOverride seeds addr = _
  have valid : addr.extractLsb' 0 2 = 1#2 ∧ seedAddress (seedCoordinate addr) = addr := ⟨tag, fixed⟩
  unfold seedOverride lowCoordinate
  dsimp only
  rw [if_pos valid, coord]

noncomputable def seededReference (E : Finset Query) (all : SecPlanting.structuredQueries ⊆ E)
    (sk : SecretKey) (seeds : SecPlanting.Words SecPlanting.SeedSite)
    (rows : SecPlanting.Words Address) (base : SecPlanting.Words E) : Hash :=
  SecBlindGame.reference SecBlindGame.decodeFrame (lowLabels (seedOverride seeds) rows)
    (highLabels rows) (SecTransfer.extend E ∅ ((SecPlanting.seedCircuit E all sk).overlay seeds base))

theorem seededReference_installed (E : Finset Query) (all : SecPlanting.structuredQueries ⊆ E)
    (sk : SecretKey) (seeds : SecPlanting.Words SecPlanting.SeedSite)
    (rows : SecPlanting.Words Address) (base : SecPlanting.Words E) :
    InstalledCircuit (seededReference E all sk seeds rows base) sk (lowLabels (seedOverride seeds) rows)
      (highLabels rows) := by
  constructor
  · intro kind layer pair tree
    rw [seededReference, SecBlindGame.reference]
    have decoded : SecBlindGame.decodeFrame (reqPrfSecret kind layer pair tree (skSeed sk)) = none := by
      simp [SecBlindGame.decodeFrame, tagOf_reqPrfSecret]
    rw [decoded]
    change SecTransfer.extend E ∅ ((SecPlanting.seedCircuit E all sk).overlay seeds base)
      (reqPrfSecret kind layer pair tree (skSeed sk)) = _
    rw [SecPlanting.seedCircuit_read E all sk seeds base kind layer pair tree]
    simp only [lowLabels, seedOverride_secret, Bool.false_eq_true, if_false, if_true, Option.getD_some]
    exact (BlindCore.splitAnswer.symm_apply_apply (seeds (SecPlanting.seedSite kind layer pair tree))).symm
  · intro q f decoded matched
    simp [seededReference, SecBlindGame.reference, decoded, matched]

/-- Eager sampling of the shared oracle can plant the private paired seeds
    and the ordinary circuit, keeping the remaining queries in one table. -/
theorem seededReference_law (E : Finset Query) (all : SecPlanting.structuredQueries ⊆ E)
    (sk : SecretKey) {α : Type} (k : Hash → ProbComp α) :
    𝒮[($ᵗ SecPlanting.Words E) >>= fun base => k (SecTransfer.extend E ∅ base)] =
      𝒮[(do
        let seeds ← $ᵗ SecPlanting.Words SecPlanting.SeedSite
        let rows ← $ᵗ SecPlanting.Words Address
        let base ← $ᵗ SecPlanting.Words E
        k (seededReference E all sk seeds rows base))] := by
  let S := SecPlanting.seedCircuit E all sk
  rw [S.overlay_draw_bind (fun base => k (SecTransfer.extend E ∅ base))]
  apply evalSPMF_bind_congr' _
  intro seeds
  let overrides := seedOverride seeds
  let C := ordinaryCircuit E overrides
  rw [C.overlay_draw_bind (fun base => k (SecTransfer.extend E ∅ (S.overlay seeds base)))]
  apply evalSPMF_bind_congr' _
  intro rows
  apply evalSPMF_bind_congr' _
  intro base
  have disjoint (i j q) (seed : S.request seeds i = some q) (ordinary : C.request rows j = some q) : False := by
    have seedEq : SecPlanting.seedRequest sk i = q.val := congrArg Subtype.val (Option.some.inj seed)
    obtain ⟨f, decoded, _, _⟩ := chooseRequest_spec ordinary
    have t := (SecBlindGame.decodeFrame_domain decoded).1
    rw [← seedEq, SecPlanting.seedRequest_tag] at t
    contradiction
  rw [C.overlay_comm S rows seeds base (fun j i q hc hs => disjoint i j q hs hc)]
  apply congrArg (fun h => 𝒮[k h])
  symm
  unfold seededReference
  refine referenceHash_eq_programmed E C rows _ _ _ _ ?_ ?_ ?_
  · intro q outside
    cases hd : SecBlindGame.decodeFrame q with
    | none => rfl
    | some frame =>
      exact (outside (all ((SecPlanting.mem_structuredQueries q).mpr
        (SecBlindGame.decodeFrame_bounded q frame hd)))).elim
  · exact circuitOfDecoder_lookup E _ _ _ (ordinaryDecoderLaw E overrides) rows
  · intro q i frame read decoded
    have site := circuitOfDecoder_output E _ _ _ (ordinaryDecoderLaw E overrides) rows q i frame read decoded
    subst i
    rw [lowLabels, highLabels, seedOverride_public _ _ (SecBlindGame.decodeFrame_domain decoded).2.2,
      Option.getD_none]
    exact (BlindCore.splitAnswer.symm_apply_apply (rows frame.site)).symm

private noncomputable def partitionTable {A B R : Type} (f : A → B) (hf : Function.Injective f) :
    (B → R) ≃ (A → R) × ({b : B // b ∉ Set.range f} → R) := by
  classical
  refine {
    toFun := fun g => (g ∘ f, fun b => g b.val)
    invFun := fun t b => if h : b ∈ Set.range f then t.1 (Classical.choose h) else t.2 ⟨b, h⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro g
    funext b
    by_cases h : b ∈ Set.range f
    · simp only [dif_pos h, Function.comp_apply, Classical.choose_spec h]
    · simp only [dif_neg h]
  · intro t
    apply Prod.ext
    · funext a
      let h : f a ∈ Set.range f := ⟨a, rfl⟩
      simp only [Function.comp_apply, dif_pos h, hf (Classical.choose_spec h)]
    · funext b
      simp only [dif_neg b.property]

private theorem restrict_uniform {A B R : Type} [Fintype A] [Fintype B] [Fintype R] [SampleableType R]
    [SampleableType ((A → R))] [SampleableType ((B → R))]
    (f : A → B) (hf : Function.Injective f) :
    𝒮[(fun g => g ∘ f) <$> ($ᵗ (B → R))] = 𝒮[$ᵗ (A → R)] := by
  classical
  let e := partitionTable (R := R) f hf
  calc
    _ = 𝒮[Prod.fst <$> (e <$> ($ᵗ (B → R)))] := by rw [Functor.map_map]; rfl
    _ = 𝒮[Prod.fst <$> ($ᵗ ((A → R) × ({b : B // b ∉ Set.range f} → R)))] := by
      rw [evalSPMF_map, evalSPMF_map_bijective_uniform_cross _ e e.bijective, ← evalSPMF_map]
    _ = _ := evalSPMF_map_fst_uniformSample_prod

private def splitSeedRows : SecPlanting.Words SecPlanting.SeedSite ≃
    BlindCore.Table (SecPlanting.SeedSite × Bool) where
  toFun g q := if q.2 then (BlindCore.splitAnswer (g q.1)).2 else
    (BlindCore.splitAnswer (g q.1)).1
  invFun labels i := BlindCore.splitAnswer.symm (labels (i, false), labels (i, true))
  left_inv g := by
    funext i
    exact BlindCore.splitAnswer.symm_apply_apply (g i)
  right_inv labels := by
    funext q
    obtain ⟨i, b⟩ := q
    cases b
    · exact congrArg Prod.fst (BlindCore.splitAnswer.apply_symm_apply _)
    · exact congrArg Prod.snd (BlindCore.splitAnswer.apply_symm_apply _)

private abbrev LowCoordinates := (SecPlanting.SeedSite × Bool) ⊕ Address

private def separateTables :
    (SecPlanting.Words SecPlanting.SeedSite × SecPlanting.Words Address) ≃
      (BlindCore.Table Address × BlindCore.Table LowCoordinates) where
  toFun t := (highLabels t.2, Sum.elim (splitSeedRows t.1) (fun a => (t.2 a).extractLsb' 0 128))
  invFun v := (splitSeedRows.symm (v.2 ∘ Sum.inl),
    fun a => BlindCore.splitAnswer.symm (v.2 (.inr a), v.1 a))
  left_inv t := by
    apply Prod.ext
    · exact splitSeedRows.symm_apply_apply t.1
    · funext a
      exact BlindCore.splitAnswer.symm_apply_apply (t.2 a)
  right_inv v := by
    apply Prod.ext
    · funext a
      exact congrArg Prod.snd (BlindCore.splitAnswer.apply_symm_apply (v.2 (.inr a), v.1 a))
    · funext i
      cases i with
      | inl i => exact congrFun (splitSeedRows.apply_symm_apply (v.2 ∘ Sum.inl)) i
      | inr a =>
        exact congrArg Prod.fst (BlindCore.splitAnswer.apply_symm_apply (v.2 (.inr a), v.1 a))

/-- Splitting private seed rows into their paired halves leaves the low
label table uniform and independent of the high-half table. -/
theorem label_tables_uniform :
    𝒮[do
      let priv ← $ᵗ SecPlanting.Words SecPlanting.SeedSite
      let ord ← $ᵗ SecPlanting.Words Address
      pure (highLabels ord, lowLabels (seedOverride priv) ord)] =
    𝒮[($ᵗ (BlindCore.Table Address × BlindCore.Table Address))] := by
  let project : BlindCore.Table Address × BlindCore.Table LowCoordinates →
      BlindCore.Table Address × BlindCore.Table Address := fun t => (t.1, t.2 ∘ lowCoordinate)
  calc
    _ = 𝒮[do
      let t ← $ᵗ (SecPlanting.Words SecPlanting.SeedSite × SecPlanting.Words Address)
      pure (project (separateTables t))] := by
      rw [evalSPMF_bind, evalSPMF_bind, SecPlanting.Circuit.uniform_product]
      simp only [evalSPMF_bind, evalSPMF_pure, bind_assoc, pure_bind]
      apply bind_congr
      intro seeds
      apply bind_congr
      intro rows
      congr 2
      funext a
      unfold lowLabels seedOverride separateTables
      cases h : lowCoordinate a with
      | inl coord =>
        cases coord with
        | mk site side => cases side <;> simp [h, splitSeedRows, BlindCore.splitAnswer]
      | inr coord =>
        have ca : coord = a := by
          unfold lowCoordinate at h
          dsimp only at h
          split at h
          · cases h
          · exact (Sum.inr.inj h).symm
        simp [h, ca]
    _ = 𝒮[do let t ← $ᵗ (BlindCore.Table Address × BlindCore.Table LowCoordinates); pure (project t)] := by
      calc
        _ = 𝒮[(separateTables <$> ($ᵗ (SecPlanting.Words SecPlanting.SeedSite × SecPlanting.Words Address))) >>=
            fun t => pure (project t)] := by rw [bind_map_left]
        _ = _ := by
          rw [evalSPMF_bind, evalSPMF_map_bijective_uniform_cross _ separateTables separateTables.bijective,
            ← evalSPMF_bind]
    _ = _ := by
      rw [evalSPMF_bind, SecPlanting.Circuit.uniform_product, SecPlanting.Circuit.uniform_product]
      simp only [evalSPMF_bind, evalSPMF_pure, bind_assoc, pure_bind]
      apply bind_congr
      intro auxiliary
      have law := restrict_uniform (R := BitVec 128) lowCoordinate lowCoordinate_injective
      rw [evalSPMF_map] at law
      change (𝒮[$ᵗ BlindCore.Table LowCoordinates] >>= fun g => pure (auxiliary, g ∘ lowCoordinate)) =
        (𝒮[$ᵗ BlindCore.Table Address] >>= fun g => pure (auxiliary, g))
      rw [← law, bind_map_left]

section GrindPlanting

open SecBlindGame (GrindPosition GrindSite decodeGrindSite decodeGrindSite_request decodeGrindSite_sound)

def restrictGrinds (g : Address → BitVec 16 → BitVec 256) : SecPlanting.Words GrindSite :=
  fun i => g (SecBlindGame.grindAddress i.1) i.2

/-- Every parsed grind position selects a different address in the blind
    table, so its counter rows are independent uniforms. -/
theorem restrictGrinds_uniform :
    𝒮[restrictGrinds <$> ($ᵗ (Address → BitVec 16 → BitVec 256))] = 𝒮[$ᵗ SecPlanting.Words GrindSite] := by
  let e : (Address → BitVec 16 → BitVec 256) ≃ ((Address × BitVec 16) → BitVec 256) :=
    ⟨fun f i => f i.1 i.2, fun f a c => f (a, c), fun f => rfl, fun f => rfl⟩
  let inject (i : GrindSite) : Address × BitVec 16 := (SecBlindGame.grindAddress i.1, i.2)
  have inj : Function.Injective inject := by
    intro a b same
    exact Prod.ext (SecBlindGame.grindAddress_injective (congrArg Prod.fst same))
      (congrArg (fun x : Address × BitVec 16 => x.2) same)
  calc
    _ = 𝒮[(fun f => f ∘ inject) <$> (e <$> ($ᵗ (Address → BitVec 16 → BitVec 256)))] := by
      rw [Functor.map_map]
      rfl
    _ = 𝒮[(fun f => f ∘ inject) <$> ($ᵗ ((Address × BitVec 16) → BitVec 256))] := by
      rw [evalSPMF_map, evalSPMF_map_bijective_uniform_cross _ e e.bijective, ← evalSPMF_map]
    _ = _ := restrict_uniform inject inj

private def grindWire (child : GrindPosition → Node) (i : GrindSite) : Query :=
  reqWotsGrind i.1.1.val i.1.2.1.val i.2.toNat i.1.2.2 (child i.1)

private theorem grindWire_injective (child : GrindPosition → Node) :
    Function.Injective (grindWire child) := by
  intro i j eq
  have words := Extraction.qBlock1_words (by simpa only [grindWire, reqWotsGrind] using eq)
  have hw := congrArg BitVec.toNat words.1
  have il := i.1.1.isLt
  have jl := j.1.1.isLt
  have ia := i.1.2.1.isLt
  have ja := j.1.2.1.isLt
  have ic := i.2.isLt
  have jc := j.2.isLt
  simp only [w0Hdr, BitVec.toNat_ofNat] at hw
  refine Prod.ext (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) words.2.1))
    (BitVec.eq_of_toNat_eq ?_) <;> omega

private def grindEligible (words : SecPlanting.Words GrindSite) (i : GrindSite) : Prop :=
  ∀ ctr : BitVec 16, ctr.toNat < i.2.toNat →
    let d := loNode (words (i.1, ctr))
    digitSum d.1 d.2 ≠ TARGET_SUM

private theorem grindWire_bounded (child : GrindPosition → Node) (i : GrindSite) :
    grindWire child i ∈ SecPlanting.structuredQueries := by
  rw [SecPlanting.mem_structuredQueries]
  exact (by decide : (0 : Nat) < 6)

/-- Program the canonical grind counters up to and including the first
success. The request to be programmed depends only on earlier answers. -/
noncomputable def grindCircuit (E : Finset Query) (all : SecPlanting.structuredQueries ⊆ E)
    (child : GrindPosition → Node) : SecPlanting.Circuit GrindSite E := by
  classical
  refine {
    rank := fun i => i.2.toNat
    request := fun words i => if grindEligible words i then
      some ⟨grindWire child i, all (grindWire_bounded child i)⟩ else none
    causal := ?_
    unique := ?_ }
  · intro g g' i eq
    have same : grindEligible g i ↔ grindEligible g' i := by
      constructor
      · intro h ctr hc
        have he : g (i.1, ctr) = g' (i.1, ctr) := eq (i.1, ctr) hc
        simpa only [he] using h ctr hc
      · intro h ctr hc
        have he : g (i.1, ctr) = g' (i.1, ctr) := eq (i.1, ctr) hc
        simpa only [← he] using h ctr hc
    by_cases h : grindEligible g i
    · rw [if_pos h, if_pos (same.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (same.mpr h'))]
  · intro g g' i j r h₁ h₂
    split at h₁
    · split at h₂
      · exact grindWire_injective child (congrArg Subtype.val (Option.some.inj (h₁.trans h₂.symm)))
      · cases h₂
    · cases h₁

private def grindPrefix (g : SecPlanting.Words GrindSite) (p : GrindPosition) : BlindCore.GrindPrefix :=
  selectPrefix (fun c => g (p, c))

private theorem grindPrefix_answer (g : SecPlanting.Words GrindSite) (p : GrindPosition) (c : BitVec 16) :
    (grindPrefix g p).answer c = g (p, c) := by
  unfold grindPrefix selectPrefix
  split <;> rfl

private theorem grindEligible_iff (g : SecPlanting.Words GrindSite) (i : GrindSite) :
    grindEligible g i ↔ i.2.toNat ≤ (grindPrefix g i.1).last.toNat := by
  let answers (c : BitVec 16) := g (i.1, c)
  have installed : InstalledPrefix (counterHash answers) 0 0 0#64 (0#64, 0#64) (grindPrefix g i.1) := by
    apply selectPrefix_installed
    intro c _
    rw [counterHash_eq]
    simp
    rfl
  constructor
  · intro eligible
    by_contra! h
    have noHit : ¬ grindValid ((grindPrefix g i.1).answer (grindPrefix g i.1).last) := by
      rw [grindPrefix_answer]
      exact eligible _ h
    have last := installed.exhausted noHit
    have bound := i.2.isLt
    omega
  · intro bound ctr ct
    change ¬ grindValid (g (i.1, ctr))
    rw [← grindPrefix_answer g i.1 ctr]
    exact installed.failures ctr (ct.trans_le bound)

theorem grindCircuit_lookup (E : Finset Query) (all : SecPlanting.structuredQueries ⊆ E)
    (child : GrindPosition → Node) (g : SecPlanting.Words GrindSite) (i : GrindSite) (q : E) :
    (grindCircuit E all child).request g i = some q ↔
      grindWire child i = q.val ∧ i.2.toNat ≤ (grindPrefix g i.1).last.toNat := by
  simp only [grindCircuit, grindEligible_iff]
  split
  · rename_i h
    simp only [Option.some.injEq, Subtype.ext_iff, and_true, h]
  · rename_i h
    simp only [reduceCtorEq, h, and_false]

theorem grindCircuit_domain (E : Finset Query) (all : SecPlanting.structuredQueries ⊆ E)
    (child : GrindPosition → Node) (g : SecPlanting.Words GrindSite) (i : GrindSite) (q : E)
    (hit : (grindCircuit E all child).request g i = some q) :
    tagOf q.val = 0 ∧ kindOf q.val = 3 := by
  rw [← ((grindCircuit_lookup E all child g i q).mp hit).1]
  exact ⟨tagOf_reqWotsGrind .., kindOf_reqWotsGrind ..⟩

theorem grindCircuit_answer (E : Finset Query) (all : SecPlanting.structuredQueries ⊆ E)
    (child : GrindPosition → Node) (g : SecPlanting.Words GrindSite) (base : SecPlanting.Words E)
    (q : Query) (i : GrindSite) (claim : Node)
    (decoded : decodeGrindSite q = some (i, claim)) :
    SecTransfer.extend E ∅ ((grindCircuit E all child).overlay g base) q =
      if claim = child i.1 ∧ i.2.toNat ≤ (grindPrefix g i.1).last.toNat then g i
      else SecTransfer.extend E ∅ base q := by
  have inside : q ∈ E := by
    apply all
    rw [SecPlanting.mem_structuredQueries, decodeGrindSite_sound decoded]
    exact grindWire_bounded (fun _ => claim) i |> (SecPlanting.mem_structuredQueries _).mp
  let r : E := ⟨q, inside⟩
  have iffRead (j : GrindSite) :
      (grindCircuit E all child).request g j = some r ↔
        j = i ∧ claim = child i.1 ∧ i.2.toNat ≤ (grindPrefix g i.1).last.toNat := by
    rw [grindCircuit_lookup]
    constructor
    · intro ⟨wire, within⟩
      have known := decodeGrindSite_request j (child j.1)
      change decodeGrindSite (grindWire child j) = some (j, child j.1) at known
      rw [wire] at known
      have eq := Option.some.inj (known.symm.trans decoded)
      obtain ⟨rfl, e⟩ := Prod.mk.inj eq
      exact ⟨rfl, e.symm, within⟩
    · rintro ⟨rfl, rfl, within⟩
      exact ⟨(decodeGrindSite_sound decoded).symm, within⟩
  split
  · rename_i hit
    exact SecPlanting.Circuit.extend_at E _ ((iffRead i).mpr ⟨rfl, hit⟩)
  · rename_i miss
    simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_pos inside]
    apply SecPlanting.Circuit.overlay_off
    intro j h
    exact miss ((iffRead j).mp h).2

theorem grindCircuit_prefix_read (E : Finset Query) (all : SecPlanting.structuredQueries ⊆ E)
    (child : GrindPosition → Node) (g : SecPlanting.Words GrindSite) (base : SecPlanting.Words E)
    (i : GrindSite) (within : i.2.toNat ≤ (grindPrefix g i.1).last.toNat) :
    SecTransfer.extend E ∅ ((grindCircuit E all child).overlay g base) (grindWire child i) = g i := by
  let q : E := ⟨grindWire child i, all (grindWire_bounded child i)⟩
  have hit : (grindCircuit E all child).request g i = some q := by
    simp only [grindCircuit, if_pos ((grindEligible_iff g i).mpr within)]
    rfl
  exact SecPlanting.Circuit.extend_at E _ hit

def grindChildLabel (g : BlindCore.Table Address) (p : GrindPosition) : Node :=
  unpackNode (g (SecBlindGame.grindChild p.1.val p.2.1.val p.2.2))

noncomputable def plantedReference (E : Finset Query) (all : SecPlanting.structuredQueries ⊆ E)
    (sk : SecretKey) (seeds : SecPlanting.Words SecPlanting.SeedSite) (rows : SecPlanting.Words Address)
    (grinds : SecPlanting.Words GrindSite) (base : SecPlanting.Words E) : Hash :=
  let low := lowLabels (seedOverride seeds) rows
  let C := grindCircuit E all (grindChildLabel low)
  seededReference E all sk seeds rows (C.overlay grinds base)

theorem plantedReference_congr_at (E : Finset Query) (all : SecPlanting.structuredQueries ⊆ E)
    (sk : SecretKey) (seeds : SecPlanting.Words SecPlanting.SeedSite) (rows : SecPlanting.Words Address)
    (grinds : SecPlanting.Words GrindSite) {base other : SecPlanting.Words E}
    (q : Query) (same : ∀ mem : q ∈ E, base ⟨q, mem⟩ = other ⟨q, mem⟩) :
    plantedReference E all sk seeds rows grinds base q =
      plantedReference E all sk seeds rows grinds other q := by
  let low := lowLabels (seedOverride seeds) rows
  let C := grindCircuit E all (grindChildLabel low)
  let S := SecPlanting.seedCircuit E all sk
  have residual : SecTransfer.extend E ∅ (S.overlay seeds (C.overlay grinds base)) q =
      SecTransfer.extend E ∅ (S.overlay seeds (C.overlay grinds other)) q := by
    by_cases mem : q ∈ E
    · simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_pos mem]
      exact S.overlay_congr_at (C.overlay_congr_at (same mem))
    · simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_neg mem]
  unfold plantedReference seededReference SecBlindGame.reference
  simp only [low, C, S, residual]

theorem plantedReference_law (E : Finset Query) (all : SecPlanting.structuredQueries ⊆ E)
    (sk : SecretKey) {α : Type} (k : Hash → ProbComp α) :
    𝒮[($ᵗ SecPlanting.Words E) >>= fun base => k (SecTransfer.extend E ∅ base)] =
      𝒮[(do
        let seeds ← $ᵗ SecPlanting.Words SecPlanting.SeedSite
        let rows ← $ᵗ SecPlanting.Words Address
        let grinds ← $ᵗ SecPlanting.Words GrindSite
        let base ← $ᵗ SecPlanting.Words E
        k (plantedReference E all sk seeds rows grinds base))] := by
  rw [seededReference_law E all sk k]
  apply evalSPMF_bind_congr' _
  intro seeds
  apply evalSPMF_bind_congr' _
  intro rows
  let C := grindCircuit E all (grindChildLabel (lowLabels (seedOverride seeds) rows))
  exact C.overlay_draw_bind (fun base => k (seededReference E all sk seeds rows base))

theorem plantedReference_installed (E : Finset Query) (all : SecPlanting.structuredQueries ⊆ E)
    (sk : SecretKey) (seeds : SecPlanting.Words SecPlanting.SeedSite) (rows : SecPlanting.Words Address)
    (grinds : SecPlanting.Words GrindSite) (base : SecPlanting.Words E) :
    InstalledCircuit (plantedReference E all sk seeds rows grinds base) sk (lowLabels (seedOverride seeds) rows)
      (highLabels rows) :=
  seededReference_installed E all sk seeds rows _

theorem plantedReference_grind (E : Finset Query) (all : SecPlanting.structuredQueries ⊆ E)
    (sk : SecretKey) (seeds : SecPlanting.Words SecPlanting.SeedSite) (rows : SecPlanting.Words Address)
    (grinds : SecPlanting.Words GrindSite) (base : SecPlanting.Words E)
    (q : Query) (i : GrindSite) (claim : Node) (decoded : decodeGrindSite q = some (i, claim)) :
    plantedReference E all sk seeds rows grinds base q =
      if claim = grindChildLabel (lowLabels (seedOverride seeds) rows) i.1 ∧
        i.2.toNat ≤ (grindPrefix grinds i.1).last.toNat then grinds i
      else SecTransfer.extend E ∅ base q := by
  have wire := decodeGrindSite_sound decoded
  have tag : tagOf q = 0 := by rw [wire, tagOf_reqWotsGrind]
  have kind : kindOf q = 3 := by rw [wire, kindOf_reqWotsGrind]
  have mem : q ∈ E := by
    apply all
    rw [SecPlanting.mem_structuredQueries, wire]
    exact (by decide : (0 : Nat) < 6)
  rw [plantedReference, seededReference, SecBlindGame.reference]
  simp only [SecBlindGame.decodeFrame, tag, kind, ne_eq, not_true_eq_false, if_false]
  let C := grindCircuit E all (grindChildLabel (lowLabels (seedOverride seeds) rows))
  let S := SecPlanting.seedCircuit E all sk
  have off : ∀ j, S.request seeds j ≠ some (⟨q, mem⟩ : E) := by
    intro j hit
    have eq : SecPlanting.seedRequest sk j = q := congrArg Subtype.val (Option.some.inj hit)
    rw [← eq, SecPlanting.seedRequest_tag] at tag
    contradiction
  change SecTransfer.extend E ∅ (S.overlay seeds (C.overlay grinds base)) q = _
  have clean : SecTransfer.extend E ∅ (S.overlay seeds (C.overlay grinds base)) q =
      SecTransfer.extend E ∅ (C.overlay grinds base) q := by
    simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_pos mem, S.overlay_off off]
  rw [clean]
  exact grindCircuit_answer E all _ grinds base q i claim decoded

theorem plantedReference_prefix (E : Finset Query) (all : SecPlanting.structuredQueries ⊆ E)
    (sk : SecretKey) (seeds : SecPlanting.Words SecPlanting.SeedSite) (rows : SecPlanting.Words Address)
    (grinds : SecPlanting.Words GrindSite) (base : SecPlanting.Words E)
    (tree : BitVec 64) (l : Fin 5) :
    let h := plantedReference E all sk seeds rows grinds base
    let pos : GrindPosition :=
      (⟨l.val, l.isLt.trans (by decide)⟩, ⟨Extraction.leafAt tree l.val, leafAt_lt tree l.val⟩,
        Extraction.treeAt tree (l.val + 1))
    InstalledPrefix h pos.1.val pos.2.1.val pos.2.2 (Extraction.childAt h sk tree l.val)
      (selectPrefix (fun c => grinds (pos, c))) := by
  dsimp only
  apply selectPrefix_installed
  intro c hc
  let h := plantedReference E all sk seeds rows grinds base
  let pos : GrindPosition :=
    (⟨l.val, l.isLt.trans (by decide)⟩, ⟨Extraction.leafAt tree l.val, leafAt_lt tree l.val⟩,
      Extraction.treeAt tree (l.val + 1))
  let child := Extraction.childAt h sk tree l.val
  have eq : child = grindChildLabel (lowLabels (seedOverride seeds) rows) pos :=
    installed_child (plantedReference_installed E all sk seeds rows grinds base) tree l
  let i : GrindSite := (pos, c)
  exact (plantedReference_grind E all sk seeds rows grinds base _ i child
    (decodeGrindSite_request i child)).trans (if_pos ⟨eq, hc⟩)

/-- Away from secret and grind requests, the planted hash is exactly the
    ordinary selective-disclosure reference. -/
theorem plantedReference_public (E : Finset Query) (all : SecPlanting.structuredQueries ⊆ E)
    (sk : SecretKey) (seeds : SecPlanting.Words SecPlanting.SeedSite) (rows : SecPlanting.Words Address)
    (grinds : SecPlanting.Words GrindSite) (base : SecPlanting.Words E) (q : Query)
    (noGrind : decodeGrindSite q = none)
    (noSeed : ∀ kind layer pair tree, reqPrfSecret kind layer pair tree (skSeed sk) ≠ q) :
    plantedReference E all sk seeds rows grinds base q =
      SecBlindGame.reference SecBlindGame.decodeFrame (lowLabels (seedOverride seeds) rows)
        (highLabels rows) (SecTransfer.extend E ∅ base) q := by
  classical
  let C := grindCircuit E all (grindChildLabel (lowLabels (seedOverride seeds) rows))
  let S := SecPlanting.seedCircuit E all sk
  have residual : SecTransfer.extend E ∅ (S.overlay seeds (C.overlay grinds base)) q =
      SecTransfer.extend E ∅ base q := by
    by_cases mem : q ∈ E
    · let r : E := ⟨q, mem⟩
      have noS (d) (hit : S.request seeds d = some r) : False := by
        have eq : SecPlanting.seedRequest sk d = q := congrArg Subtype.val (Option.some.inj hit)
        obtain ⟨kind, l, i, t, request⟩ := SecPlanting.seedRequest_origin sk d
        exact noSeed kind l i t (request.trans eq)
      have noC (i) (hit : C.request grinds i = some r) : False := by
        have eq := ((grindCircuit_lookup E all _ grinds i r).mp hit).1
        change grindWire _ i = q at eq
        have decoded := decodeGrindSite_request i (grindChildLabel (lowLabels (seedOverride seeds) rows) i.1)
        change decodeGrindSite (grindWire _ i) = _ at decoded
        rw [eq, noGrind] at decoded
        cases decoded
      simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_pos mem]
      rw [S.overlay_off noS, C.overlay_off noC]
    · simp only [SecTransfer.extend, QueryCache.empty_apply, Option.getD_none, dif_neg mem]
  unfold plantedReference seededReference SecBlindGame.reference
  dsimp only [S, C] at residual
  rw [residual]

theorem plantedReference_nonzero_tag (E : Finset Query) (all : SecPlanting.structuredQueries ⊆ E)
    (sk : SecretKey) (seeds : SecPlanting.Words SecPlanting.SeedSite) (rows : SecPlanting.Words Address)
    (grinds : SecPlanting.Words GrindSite) (base : SecPlanting.Words E) (q : Query)
    (noFrame : tagOf q ≠ 0) (noSeed : tagOf q ≠ 1) :
    plantedReference E all sk seeds rows grinds base q = SecTransfer.extend E ∅ base q := by
  have noGrind : decodeGrindSite q = none := (SecBlindGame.decodeGrindSite_none q).mpr (by
    simp only [SecBlindGame.decodeGrind, noFrame, false_and, if_false])
  have noSecret kind layer pair tree (eq : reqPrfSecret kind layer pair tree (skSeed sk) = q) : False :=
    noSeed ((congrArg tagOf eq).symm.trans (tagOf_reqPrfSecret ..))
  rw [plantedReference_public E all sk seeds rows grinds base q noGrind noSecret]
  have noDecoded : SecBlindGame.decodeFrame q = none := by
    unfold SecBlindGame.decodeFrame
    rw [if_pos noFrame]
  simp only [SecBlindGame.reference, noDecoded]

private theorem frame_no_grind {q : Query} {f : Frame Address}
    (decoded : SecBlindGame.decodeFrame q = some f) : decodeGrindSite q = none := by
  apply (SecBlindGame.decodeGrindSite_none q).mpr
  have kind := (SecBlindGame.decodeFrame_domain decoded).2.1
  simp [SecBlindGame.decodeGrind, kind]

/-- A clear ordinary frame agrees with the canonical request whenever it
    returns the canonical node, and each required input was already visible. -/
theorem planted_ordinary_binding (E : Finset Query) (all : SecPlanting.structuredQueries ⊆ E)
    (sk : SecretKey) (seeds : SecPlanting.Words SecPlanting.SeedSite) (rows : SecPlanting.Words Address)
    (grinds : SecPlanting.Words GrindSite) (base : SecPlanting.Words E)
    (q canonical : Query) (s : SecBlindGame.State Address) (bad : Bool)
    (f f' : Frame Address)
    (frame : SecBlindGame.decodeFrame q = some f) (honestFrame : SecBlindGame.decodeFrame canonical = some f')
    (site : f.site = f'.site)
    (honest : f'.Matches (lowLabels (seedOverride seeds) rows))
    (valid : SecBlindGame.Coherent SecBlindGame.decodeFrame (lowLabels (seedOverride seeds) rows)
      (SecTransfer.extend E ∅ base) s)
    (out : (BitVec 256 × SecBlindGame.State Address) × (BlindCore.Record Address × Bool))
    (run : out ∈ support ((simulateQ (BlindCore.fixedMonitor (lowLabels (seedOverride seeds) rows)
      (SecTransfer.extend E ∅ base)) (SecBlindGame.request SecBlindGame.decodeFrame (highLabels rows) q s)).run
      (s.seen, bad))) (clear : out.2.2 = false)
    (hit : loNode (plantedReference E all sk seeds rows grinds base q) =
      loNode (plantedReference E all sk seeds rows grinds base canonical)) :
    q = canonical ∧ ∀ p ∈ f.inputs, s.seen p.1 = some p.2 := by
  let g := lowLabels (seedOverride seeds) rows
  let residual := SecTransfer.extend E ∅ base
  have publicWire {r : Query} {frame : Frame Address} (decoded : SecBlindGame.decodeFrame r = some frame) :
      plantedReference E all sk seeds rows grinds base r =
        SecBlindGame.reference SecBlindGame.decodeFrame g (highLabels rows) residual r := by
    apply plantedReference_public E all
    · exact frame_no_grind decoded
    · intro kind layer pair tree eq
      have tg := congrArg tagOf eq
      rw [tagOf_reqPrfSecret, (SecBlindGame.decodeFrame_domain decoded).1] at tg
      contradiction
  rw [publicWire frame, publicWire honestFrame, ← unpack_low, ← unpack_low] at hit
  have slices := congrArg packNode hit
  simp only [packNode_unpackNode] at slices
  exact SecBlindGame.request_no_collision SecBlindGame.decodeFrame g (highLabels rows) residual q canonical
    s bad valid f f' frame honestFrame site honest
    (fun matched => SecBlindGame.decodeFrame_unique g q canonical f f' frame honestFrame site matched honest)
    out run clear slices

attribute [local irreducible] grindPrefix selectPrefix

/-- A verifier grind that returns the canonical digest on a clear path
    uses the canonical child and first successful counter. -/
theorem planted_grind_binding (g : BlindCore.Table Address) (grinds : SecPlanting.Words GrindSite)
    (residual : Hash) (q : Query) (i : GrindSite) (claim : Node) (decoded : decodeGrindSite q = some (i, claim))
    (s : SecBlindGame.State Address) (bad : Bool) (sound : SecBlindGame.Sound g s.seen)
    (cacheClear : ∀ y, s.cache q = some y → y.extractLsb' 0 128 ≠ (grindPrefix grinds i.1).target)
    (out : BitVec 256 × BlindCore.Record Address × Bool)
    (run : out ∈ support ((simulateQ (BlindCore.fixedMonitor g residual)
      (BlindCore.grindQuery s.seen (grindPrefix grinds i.1)
        (SecBlindGame.grindChild i.1.1.val i.1.2.1.val i.1.2.2) q (packNode claim) i.2 (s.cache q))).run
      (s.seen, bad)))
    (clear : out.2.2 = false) (hit : out.1.extractLsb' 0 128 = (grindPrefix grinds i.1).target)
    (success : grindValid out.1) :
    q = grindWire (grindChildLabel g) (i.1, (grindPrefix grinds i.1).last) := by
  let pre := grindPrefix grinds i.1
  let child := SecBlindGame.grindChild i.1.1.val i.1.2.1.val i.1.2.2
  obtain ⟨known, within, answer⟩ :=
    BlindCore.grindQuery_clear_target g residual s.seen pre child q (packNode claim) i.2 (s.cache q) bad
      cacheClear out run clear hit
  have childEq : claim = grindChildLabel g i.1 := by
    have eq := congrArg unpackNode (sound child (packNode claim) known)
    simpa only [unpackNode_packNode, grindChildLabel] using eq
  have ctr : i.2 = pre.last := by
    have lower : ¬ i.2.toNat < pre.last.toNat := by
      intro early
      have eligible : grindEligible grinds (i.1, pre.last) :=
        (grindEligible_iff grinds (i.1, pre.last)).mpr le_rfl
      have eq := answer.trans (grindPrefix_answer grinds i.1 i.2)
      exact eligible i.2 early (Eq.mp (congrArg grindValid eq) success)
    exact BitVec.eq_of_toNat_eq (Nat.le_antisymm within (Nat.le_of_not_gt lower))
  exact (decodeGrindSite_sound decoded).trans
    (congrArg₂ (fun counter value =>
      reqWotsGrind i.1.1.val i.1.2.1.val counter i.1.2.2 value) (congrArg BitVec.toNat ctr) childEq)

theorem planted_grind_reply (E : Finset Query) (all : SecPlanting.structuredQueries ⊆ E)
    (sk : SecretKey) (seeds : SecPlanting.Words SecPlanting.SeedSite) (rows : SecPlanting.Words Address)
    (grinds : SecPlanting.Words GrindSite) (base : SecPlanting.Words E)
    (q : Query) (i : GrindSite) (claim : Node) (decoded : decodeGrindSite q = some (i, claim))
    (s : SecBlindGame.State Address)
    (sound : SecBlindGame.Sound (lowLabels (seedOverride seeds) rows) s.seen)
    (cached : ∀ y, s.cache q = some y → y = plantedReference E all sk seeds rows grinds base q)
    (out : BitVec 256 × BlindCore.Record Address × Bool)
    (run : out ∈ support ((simulateQ (BlindCore.fixedMonitor (lowLabels (seedOverride seeds) rows)
      (SecTransfer.extend E ∅ base)) (BlindCore.grindQuery s.seen (grindPrefix grinds i.1)
        (SecBlindGame.grindChild i.1.1.val i.1.2.1.val i.1.2.2) q (packNode claim) i.2 (s.cache q))).run
      (s.seen, false)))
    (clear : out.2.2 = false) : out.1 = plantedReference E all sk seeds rows grinds base q := by
  let g := lowLabels (seedOverride seeds) rows
  let child := SecBlindGame.grindChild i.1.1.val i.1.2.1.val i.1.2.2
  rw [BlindCore.grindQuery_agrees g _ s.seen (grindPrefix grinds i.1) child q (packNode claim) i.2
    (s.cache q) (sound child) out run clear]
  cases stored : s.cache q with
  | some value =>
    simpa only [BlindCore.referenceGrind, Option.getD_some] using cached value stored
  | none =>
    rw [BlindCore.referenceGrind, Option.getD_none,
      plantedReference_grind E all sk seeds rows grinds base q i claim decoded]
    have addr : packNode claim = g child ↔ claim = grindChildLabel g i.1 := by
      constructor
      · intro same
        simpa only [unpackNode_packNode, grindChildLabel] using congrArg unpackNode same
      · intro same
        simpa only [packNode_unpackNode, grindChildLabel] using congrArg packNode same
    simp only [addr, grindPrefix_answer, g]

end GrindPlanting

private theorem prfMsg_injective (key : Node) : Function.Injective (reqPrfMsg key) := by
  intro m n he
  have hw := Extraction.qBlock1_words (by simpa only [reqPrfMsg] using he)
  have hd : reqHMsg key m = reqHMsg key n := by
    simp only [reqHMsg, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2]
  exact congrArg Prod.snd (@Extraction.hMsg_input_injective (key, m) (key, n) hd)

private noncomputable def signedAnswer (sk : SecretKey) (s : SecAdvance.State) (q : Query) :
    Option (Message × SecAdvance.Row) :=
  chooseRequest (fun mr => reqPrfMsg (skPrf sk) mr.1 = q ∧ s.signed mr.1 = some mr.2)

/-- Complete a digest execution's cache to a single hash for checking
    the recorded signing replies and final verification transcript. -/
noncomputable def signedHash (base : Hash) (sk : SecretKey) (s : SecAdvance.State) : Hash :=
  fun q => if tagOf q = 3 then (s.cache q).getD (base q)
    else ((signedAnswer sk s q).map (fun mr => mr.2.1)).getD (base q)

theorem signedHash_signing_row (base : Hash) (sk : SecretKey) {s : SecAdvance.State}
    (coherent : SecAdvance.Coherent s) (m : Message) (r : SecAdvance.Row)
    (entry : s.signed m = some r) :
    let h := signedHash base sk s
    h (reqPrfMsg (skPrf sk) m) = r.1 ∧ h (SecAdvance.digestQuery m r) = r.2 := by
  have prf : signedAnswer sk s (reqPrfMsg (skPrf sk) m) = some (m, r) := by
    apply chooseRequest_of_unique ⟨rfl, entry⟩
    rintro ⟨n, w⟩ ⟨wire, answer⟩
    have same : n = m := prfMsg_injective (skPrf sk) wire
    subst n
    exact Prod.ext rfl (Option.some.inj (answer.symm.trans entry))
  constructor
  · simp [signedHash, tagOf_reqPrfMsg, prf]
  · have tag : tagOf (SecAdvance.digestQuery m r) = 3 := tagOf_reqHMsg _ _
    rw [signedHash, if_pos tag, coherent m r entry, Option.getD_some]

theorem signedHash_other (base : Hash) (sk : SecretKey) (s : SecAdvance.State) (q : Query)
    (noDigest : tagOf q ≠ 3) (noPrf : ∀ m, reqPrfMsg (skPrf sk) m ≠ q) :
    signedHash base sk s q = base q := by
  rw [signedHash, if_neg noDigest]
  cases h : signedAnswer sk s q with
  | none => rfl
  | some entry => exact (noPrf entry.1 (chooseRequest_spec h).1).elim

theorem signedHash_installed {base sk s g hi}
    (installed : InstalledCircuit base sk g hi) : InstalledCircuit (signedHash base sk s) sk g hi := by
  constructor
  · intro kind layer pair tree
    rw [signedHash_other _ _ _ _ (by simp [tagOf_reqPrfSecret])]
    · exact installed.privateRow kind layer pair tree
    · intro m eq
      have tag := congrArg tagOf eq
      rw [tagOf_reqPrfMsg, tagOf_reqPrfSecret] at tag
      contradiction
  · intro q f frame matched
    have tag := (SecBlindGame.decodeFrame_domain frame).1
    rw [signedHash_other _ _ _ _ (by simp [tag])]
    · exact installed.publicRow q f frame matched
    · intro m eq
      have domain := congrArg tagOf eq
      rw [tagOf_reqPrfMsg, tag] at domain
      contradiction

end ShrincsGolfCandidate.V1.SecFinalTransfer
