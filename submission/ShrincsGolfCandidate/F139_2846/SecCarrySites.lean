import ShrincsGolfCandidate.F139_2846.SecCarryWidth

/-!
# F139_2846 Blind-Game Hypertree Signing Sites (`layerOpens`, `openLayer`, `openLayer_fixed_for`)
-/

namespace ShrincsGolfCandidate.F139_2846.SecFinish

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Requests Spec SecCodec BgsCode Digits DigitsCarry Simplex Extraction
open SecBlindGame (Address Frame address guardAt ownerAt edgeAt topAt chainAt xmssAt)

set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

abbrev receiptValid (l : Fin 4) (ans : BitVec 256) : Bool :=
  wotsValidAns l ans

def receiptDigit (l : Fin 4) (ans : BitVec 256) (c : Fin (htL l)) : Nat :=
  if receiptValid l ans then htW l - 1 - unrankWots l (wotsRank l ans) c else htW l

theorem receiptDigit_eq {l : Fin 4} {ans : BitVec 256} (ok : receiptValid l ans = true) (c : Fin (htL l)) :
    receiptDigit l ans c = htW l - 1 - unrankWots l (wotsRank l ans) c :=
  if_pos ok

theorem receiptDigit_le (l : Fin 4) (ans : BitVec 256) (c : Fin (htL l)) : receiptDigit l ans c ≤ htW l := by
  by_cases ok : receiptValid l ans = true
  · rw [receiptDigit_eq ok]; omega
  · simp [receiptDigit, ok]

theorem receiptValid_of_below {l : Fin 4} {ans : BitVec 256} {c : Fin (htL l)}
    (below : receiptDigit l ans c < htW l) : receiptValid l ans = true := by
  by_contra fail
  simp [receiptDigit, fail] at below

/-- The Merkle node (`NodeM`) planted at a site. -/
def nodeAtM (g : BlindCore.Table Address) (a : Address) : NodeM :=
  loNodeM (g a)

def xmssRootSite (d : HMsgDecoded) (l : Fin 4) : Address :=
  xmssAt l.val (htH l) 0 (htTreeAddr d.pos.val l)

def xmssAuthSite (d : HMsgDecoded) (l : Fin 4) (k : Fin (htH l)) : Address :=
  let sibling := (htLeafIdx d.pos.val l / 2 ^ k.val) ^^^ 1
  xmssAt l.val k.val sibling (htTreeAddr d.pos.val l)

def wotsSignSite (d : HMsgDecoded) (l : Fin 4) (ans : BitVec 256)
    (c : Fin (htL l)) : Address :=
  let digit := receiptDigit l ans c
  chainAt l.val (htLeafIdx d.pos.val l) c.val digit (htTreeAddr d.pos.val l)

def htInputSite (d : HMsgDecoded) : Fin 4 → Address
  | ⟨0, _⟩ => topAt 0 0 (bgsTree d)
  | ⟨1, _⟩ => xmssRootSite d 0
  | ⟨2, _⟩ => xmssRootSite d 1
  | ⟨3, _⟩ => xmssRootSite d 2

def tableAuth (g : BlindCore.Table Address) (d : HMsgDecoded) (l : Fin 4) (k : Fin (htH l)) : NodeM :=
  nodeAtM g (xmssAuthSite d l k)

def tableCarryTarget (g : BlindCore.Table Address) (d : HMsgDecoded) (l : Fin 4) : Nat :=
  carryTarget l (tableAuth g d l (authZero l))

def storedAuth (g : BlindCore.Table Address) (d : HMsgDecoded) (l : Fin 4) : Fin (authCount l) → NodeM :=
  fun k => tableAuth g d l ⟨k.val + 1, by have := k.isLt; unfold authCount at this; omega⟩

def receiptNode (g : BlindCore.Table Address) (d : HMsgDecoded) (l : Fin 4)
    (ans : BitVec 256) (c : Fin (htL l)) : NodeC :=
  let value := g (wotsSignSite d l ans c)
  if receiptDigit l ans c = 0 then seedLabelNode value else loNodeC value

def layerReceipt (g : BlindCore.Table Address) (d : HMsgDecoded) (l : Fin 4)
    (ctr : Nat) (ans : BitVec 256) : HtLayerSig l :=
  ⟨receiptNode g d l ans, storedAuth g d l,
    carryQuot l (tableAuth g d l (authZero l)), ctr⟩

def wotsWire (g : BlindCore.Table Address) (d : HMsgDecoded) (l : Fin 4) (c : Nat) : Query :=
  reqWotsDigest l.val (htLeafIdx d.pos.val l) c (htTreeAddr d.pos.val l) (g (htInputSite d l))

def wotsFuel (l : Fin 4) (used : Nat) : Nat := (Kq + 1 - used) * step l

def signLayerReceipt (g : BlindCore.Table Address) (residual : Hash)
    (d : HMsgDecoded) (l : Fin 4) (used : Nat) : Option (HtLayerSig l) := do
  let ctr ← findWotsCtrF residual l (htLeafIdx d.pos.val l) (htTreeAddr d.pos.val l)
    (g (htInputSite d l)) (tableCarryTarget g d l) (wotsFuel l used)
  pure (layerReceipt g d l ctr (residual (wotsWire g d l ctr)))

def wotsStop (g : BlindCore.Table Address) (r : Hash) (d : HMsgDecoded) (l : Fin 4) (used : Nat) :
    Option Nat :=
  findWotsCtrF r l (htLeafIdx d.pos.val l) (htTreeAddr d.pos.val l)
    (g (htInputSite d l)) (tableCarryTarget g d l) (wotsFuel l used)

theorem wotsStop_full_of_success {g : BlindCore.Table Address} {r : Hash}
    {d : HMsgDecoded} {l : Fin 4} {used c : Nat} (found : wotsStop g r d l used = some c) :
    wotsStop g r d l 0 = some c := by
  let pred := fun j => wotsAcceptAns l (r (wotsWire g d l j)) (tableCarryTarget g d l)
  have old : findCtrAux pred (wotsFuel l used) 0 = some c := found
  obtain ⟨start, within, good, earlier⟩ := Spec.findCtrAux_spec _ _ _ _ old
  have bound : wotsFuel l used ≤ wotsFuel l 0 := by
    unfold wotsFuel
    exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (Nat.zero_le used) _)
  exact Completeness.findCtrAux_of_first _ _ _ _ start (within.trans_le (Nat.add_le_add_left bound _)) good earlier

def preMerkleSites (d : HMsgDecoded) (l : Fin 4) : List Address :=
  let lf := htLeafIdx d.pos.val l
  let tree := htTreeAddr d.pos.val l
  (List.finRange (htH l)).map (xmssAuthSite d l) ++
    (List.range (htH l + 1)).map fun k => xmssAt l.val k (lf / 2 ^ k) tree

def layerOpens (d : HMsgDecoded) (l : Fin 4) (ans : BitVec 256) : List Address :=
  let lf := htLeafIdx d.pos.val l
  let tree := htTreeAddr d.pos.val l
  let chains := (List.finRange (htL l)).flatMap fun c =>
    let digit := receiptDigit l ans c
    (List.range' digit (htW l - digit)).map (fun step => chainAt l.val lf c.val step tree)
  chains ++ preMerkleSites d l

def exposeSites : List Address → BlindCore.Record Address →
    OracleComp (BlindCore.Blind Address) (BlindCore.Record Address)
  | [], seen => pure seen
  | a :: as, seen => do
    let label ← SecBlindGame.disclose a
    exposeSites as (Function.update seen a (some label))

def installLabels (g : BlindCore.Table Address) (sites : List Address)
    (seen : BlindCore.Record Address) : BlindCore.Record Address :=
  fun a => if a ∈ sites then some (g a) else seen a

theorem installLabels_cons (g : BlindCore.Table Address) (a : Address)
    (sites : List Address) (seen : BlindCore.Record Address) :
    installLabels g sites (Function.update seen a (some (g a))) = installLabels g (a :: sites) seen := by
  funext b
  by_cases eq : b = a
  · subst b; simp [installLabels, Function.update_self]
  · simp [installLabels, List.mem_cons, eq, Function.update_of_ne]

theorem exposeSites_fixed (g : BlindCore.Table Address) (residual : Hash)
    (sites : List Address) (seen : BlindCore.Record Address) (bad : Bool) :
    ((simulateQ (BlindCore.fixedMonitor g residual) (exposeSites sites seen)).run (seen, bad)) =
      pure (installLabels g sites seen, installLabels g sites seen, bad) := by
  induction sites generalizing seen with
  | nil =>
    have same : installLabels g [] seen = seen := by funext a; simp [installLabels]
    simp [exposeSites, same]
  | cons a sites ih =>
    simp only [exposeSites, SecBlindGame.disclose, simulateQ_bind, simulateQ_spec_query,
      StateT.run_bind, BlindCore.fixedMonitor, BlindCore.records]
    change (pure (g a, Function.update seen a (some (g a)), bad) >>= _) = _
    rw [pure_bind, ih, installLabels_cons]

def recordTable (seen : BlindCore.Record Address) : BlindCore.Table Address :=
  fun a => (seen a).getD 0

theorem recordTable_installed (g : BlindCore.Table Address) (sites : List Address)
    (seen : BlindCore.Record Address) {a : Address} (mem : a ∈ sites) :
    recordTable (installLabels g sites seen) a = g a := by
  simp only [recordTable, installLabels, if_pos mem, Option.getD_some]

theorem layerOpens_wots (d : HMsgDecoded) (l : Fin 4) (ans : BitVec 256)
    (valid : receiptValid l ans = true) (c : Fin (htL l)) : wotsSignSite d l ans c ∈ layerOpens d l ans := by
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨c, List.mem_finRange c, List.mem_map.mpr ⟨_, ?_, rfl⟩⟩
  rw [List.mem_range']
  have hw : 0 < htW l := by fin_cases l <;> decide
  have fits : receiptDigit l ans c < htW l := by rw [receiptDigit_eq valid]; omega
  exact ⟨0, by omega, by simp⟩

theorem layerOpens_auth (d : HMsgDecoded) (l : Fin 4) (ans : BitVec 256)
    (k : Fin (htH l)) : xmssAuthSite d l k ∈ layerOpens d l ans := by
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))

theorem layerReceipt_installed (g : BlindCore.Table Address) (d : HMsgDecoded)
    (l : Fin 4) (ctr : Nat) (ans : BitVec 256) (seen : BlindCore.Record Address) (valid : receiptValid l ans = true) :
    layerReceipt (recordTable (installLabels g (layerOpens d l ans) seen)) d l ctr ans =
      layerReceipt g d l ctr ans := by
  have eq : tableAuth (recordTable (installLabels g (layerOpens d l ans) seen)) d l = tableAuth g d l := by
    funext k
    simp only [tableAuth, nodeAtM, recordTable_installed _ _ _ (layerOpens_auth d l ans k)]
  have ew : receiptNode (recordTable (installLabels g (layerOpens d l ans) seen)) d l ans = receiptNode g d l ans := by
    funext c
    simp only [receiptNode, recordTable_installed _ _ _ (layerOpens_wots d l ans valid c)]
  unfold layerReceipt storedAuth
  rw [ew, eq]

def readSignHash (q : Query) (s : SecBlindGame.State Address) :
    OracleComp (BlindCore.Blind Address) (BitVec 256 × SecBlindGame.State Address) :=
  match s.cache q with
  | some y => pure (y, s)
  | none => SecBlindGame.readResidual q none s

def readWotsGrind (wire : Nat → Query) (l : Fin 4) (target : Nat) :
    (fuel start : Nat) → SecBlindGame.State Address →
      OracleComp (BlindCore.Blind Address) (Option (Nat × BitVec 256) × SecBlindGame.State Address)
  | 0, _, s => pure (none, s)
  | fuel + 1, start, s => do
    let (answer, next) ← readSignHash (wire start) s
    if wotsAcceptAns l answer target then
      pure (some (start, answer), next)
    else
      readWotsGrind wire l target fuel (start + 1) next

open private readResidual_fixed coherent_store from ShrincsGolfCandidate.F139_2846.SecBlindGame in
theorem readSignHash_fixed {decode : Query → Option (Frame Address)} (g : BlindCore.Table Address) (r : Hash)
    (q : Query) (s : SecBlindGame.State Address) (bad : Bool)
    (unframed : decode q = none) (valid : SecBlindGame.Coherent decode g r s) :
    ∃ next : SecBlindGame.State Address, next.seen = s.seen ∧
      SecBlindGame.Coherent decode g r next ∧
      ((simulateQ (BlindCore.fixedMonitor g r) (readSignHash q s)).run (s.seen, bad)) =
        pure ((r q, next), next.seen, bad) := by
  cases cached : s.cache q with
  | none =>
    refine ⟨{s with cache := s.cache.cacheQuery q (r q)}, rfl, ?_, ?_⟩
    · apply coherent_store valid q
      intro f decoded
      rw [unframed] at decoded
      cases decoded
    · rw [readSignHash, cached, readResidual_fixed]
      simp only [Option.map_none, Option.getD_none, Bool.or_false]
  | some y =>
    refine ⟨s, rfl, valid, ?_⟩
    simp only [readSignHash, cached, simulateQ_pure, StateT.run_pure, valid.cache q y cached]

theorem readWotsGrind_fixed {decode : Query → Option (Frame Address)} (g : BlindCore.Table Address) (r : Hash)
    (wire : Nat → Query) (l : Fin 4) (target : Nat) (unframed : ∀ i, decode (wire i) = none)
    (fuel start : Nat) (s : SecBlindGame.State Address) (bad : Bool)
    (valid : SecBlindGame.Coherent decode g r s) :
    ∃ next : SecBlindGame.State Address, next.seen = s.seen ∧
      SecBlindGame.Coherent decode g r next ∧
      let found := findCtrAux (fun i => wotsAcceptAns l (r (wire i)) target) fuel start
      ((simulateQ (BlindCore.fixedMonitor g r) (readWotsGrind wire l target fuel start s)).run (s.seen, bad)) =
        pure ((found.map (fun c => (c, r (wire c))), next), next.seen, bad) := by
  induction fuel generalizing start s with
  | zero => exact ⟨s, rfl, valid, rfl⟩
  | succ fuel ih =>
    obtain ⟨next, same, validNext, effect⟩ := readSignHash_fixed g r (wire start) s bad (unframed start) valid
    by_cases accept : wotsAcceptAns l (r (wire start)) target = true
    · refine ⟨next, same, validNext, ?_⟩
      simp only [readWotsGrind, simulateQ_bind, StateT.run_bind, effect, pure_bind, accept, if_true,
        simulateQ_pure, StateT.run_pure, findCtrAux, Option.map_some]
    · obtain ⟨finish, unchanged, validFinish, tail⟩ := ih (start + 1) next validNext
      refine ⟨finish, unchanged.trans same, validFinish, ?_⟩
      simpa only [readWotsGrind, simulateQ_bind, StateT.run_bind, effect, pure_bind, accept,
        Bool.false_eq_true, if_false, findCtrAux] using tail

theorem installLabels_coherent {decode : Query → Option (Frame Address)} (g : BlindCore.Table Address) (r : Hash)
    (s : SecBlindGame.State Address) (valid : SecBlindGame.Coherent decode g r s)
    (sites : List Address) :
    SecBlindGame.Coherent decode g r {s with seen := installLabels g sites s.seen} := by
  refine ⟨?_, valid.cache, valid.separated⟩
  intro a x eq
  change installLabels g sites s.seen a = some x at eq
  by_cases mem : a ∈ sites
  · exact (Option.some.inj (by simpa only [installLabels, if_pos mem] using eq)).symm
  · exact valid.seen a x (by simpa only [installLabels, if_neg mem] using eq)

def earlySites (d : HMsgDecoded) (l : Fin 4) := htInputSite d l :: preMerkleSites d l

def preparedLayer (g : BlindCore.Table Address) (d : HMsgDecoded) (l : Fin 4) (s : SecBlindGame.State Address) :
    SecBlindGame.State Address :=
  {s with seen := installLabels g (earlySites d l) s.seen}

theorem early_input (d : HMsgDecoded) (l : Fin 4) : htInputSite d l ∈ earlySites d l := List.mem_cons_self ..

theorem early_auth (d : HMsgDecoded) (l : Fin 4) (k : Fin (htH l)) :
    xmssAuthSite d l k ∈ earlySites d l :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩))

theorem input_view (g : BlindCore.Table Address) (d : HMsgDecoded) (l : Fin 4) (s : SecBlindGame.State Address) :
    wotsWire (recordTable (preparedLayer g d l s).seen) d l = wotsWire g d l := by
  funext c; simp only [wotsWire, preparedLayer, recordTable_installed _ _ _ (early_input d l)]

theorem target_view (g : BlindCore.Table Address) (d : HMsgDecoded) (l : Fin 4) (s : SecBlindGame.State Address) :
    tableCarryTarget (recordTable (preparedLayer g d l s).seen) d l = tableCarryTarget g d l := by
  simp only [tableCarryTarget, tableAuth, nodeAtM, preparedLayer,
    recordTable_installed _ _ _ (early_auth d l (authZero l))]

def openLayer (d : HMsgDecoded) (l : Fin 4) (used : Nat) (s : SecBlindGame.State Address) :
    OracleComp (BlindCore.Blind Address) (Option (HtLayerSig l) × Nat × SecBlindGame.State Address) := do
  let seen ← exposeSites (earlySites d l) s.seen
  let circuit := {s with seen := seen}
  let wire := wotsWire (recordTable seen) d l
  let target := tableCarryTarget (recordTable seen) d l
  let (found, next) ← readWotsGrind wire l target (wotsFuel l used) 0 circuit
  match found with
  | none => pure (none, wotsFuel l used, next)
  | some (c, y) =>
    let after ← exposeSites (layerOpens d l y) next.seen
    pure (some (layerReceipt (recordTable after) d l c y), c + 1, {next with seen := after})

theorem wotsStop_valid {g : BlindCore.Table Address} {r : Hash} {d : HMsgDecoded} {l : Fin 4} {used c : Nat}
    (found : wotsStop g r d l used = some c) :
    receiptValid l (r (wotsWire g d l c)) = true := by
  have good := (findCtrAux_some _ _ _ _ found).2.2.1
  exact (Bool.and_eq_true_iff.mp good).1

def grindCalls (fuel : Nat) (found : Option Nat) : Nat :=
  (found.map Nat.succ).getD fuel

theorem receipt_stop (g : BlindCore.Table Address) (r : Hash) (d : HMsgDecoded) (l : Fin 4) (used : Nat) :
    signLayerReceipt g r d l used = (wotsStop g r d l used).map (fun c => layerReceipt g d l c (r (wotsWire g d l c))) := by
  unfold signLayerReceipt wotsStop
  cases findWotsCtrF r l (htLeafIdx d.pos.val l) (htTreeAddr d.pos.val l)
    (g (htInputSite d l)) (tableCarryTarget g d l) (wotsFuel l used) <;> rfl

theorem openLayer_fixed_for {decode : Query → Option (Frame Address)} (g : BlindCore.Table Address) (r : Hash)
    (d : HMsgDecoded) (l : Fin 4) (used : Nat) (s : SecBlindGame.State Address) (bad : Bool)
    (valid : SecBlindGame.Coherent decode g r s) (noFrame : ∀ i, decode (wotsWire g d l i) = none) :
    ∃ next : SecBlindGame.State Address, SecBlindGame.Coherent decode g r next ∧
      (∀ j : Fin (htH l), next.seen (xmssAuthSite d l j) = some (g (xmssAuthSite d l j))) ∧
      ((simulateQ (BlindCore.fixedMonitor g r) (openLayer d l used s)).run (s.seen, bad)) =
        pure ((signLayerReceipt g r d l used, grindCalls (wotsFuel l used) (wotsStop g r d l used), next), next.seen, bad) := by
  let circuit := preparedLayer g d l s
  have coherent : SecBlindGame.Coherent decode g r circuit :=
    installLabels_coherent g r s valid (earlySites d l)
  have view := input_view g d l s
  have carry := target_view g d l s
  obtain ⟨next, same, validNext, grind⟩ :=
    readWotsGrind_fixed g r (wotsWire g d l) l (tableCarryTarget g d l) noFrame (wotsFuel l used) 0 circuit bad coherent
  have step :
      ((simulateQ (BlindCore.fixedMonitor g r)
        (readWotsGrind (wotsWire g d l) l (tableCarryTarget g d l) (wotsFuel l used) 0 circuit)).run
        (circuit.seen, bad)) =
        pure (((wotsStop g r d l used).map (fun c => (c, r (wotsWire g d l c))), next), next.seen, bad) := grind
  have seen (j : Fin (htH l)) : next.seen (xmssAuthSite d l j) = some (g (xmssAuthSite d l j)) := by
    rw [same]
    exact if_pos (early_auth d l j)
  simp only [openLayer, simulateQ_bind, StateT.run_bind, exposeSites_fixed, pure_bind]
  change ∃ _, _ ∧ _ ∧ (((simulateQ (BlindCore.fixedMonitor g r)
    (readWotsGrind (wotsWire (recordTable circuit.seen) d l) l (tableCarryTarget (recordTable circuit.seen) d l)
      (wotsFuel l used) 0 circuit)).run (circuit.seen, bad)) >>= _) = _
  rw [view, carry, step, pure_bind, receipt_stop]
  cases found : wotsStop g r d l used with
  | none => exact ⟨next, validNext, seen, rfl⟩
  | some c =>
    let ans := r (wotsWire g d l c)
    let sites := layerOpens d l ans
    have good : receiptValid l ans = true := wotsStop_valid found
    refine ⟨{next with seen := installLabels g sites next.seen}, installLabels_coherent g r next validNext sites,
      fun j => if_pos (layerOpens_auth d l ans j), ?_⟩
    simp only [Option.map_some, simulateQ_bind, StateT.run_bind, exposeSites_fixed, pure_bind,
      simulateQ_pure, StateT.run_pure, grindCalls, Option.getD_some, Nat.succ_eq_add_one, sites, ans,
      layerReceipt_installed g d l c _ next.seen good]

end ShrincsGolfCandidate.F139_2846.SecFinish
