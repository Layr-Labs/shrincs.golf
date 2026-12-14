import ShrincsGolfCandidate.Match.RedPkB3
import ShrincsGolfCandidate.Match.RedPkHTree

/-! The guard openings on the hash used by the signer agree with the
private memo at every selected coordinate. -/
namespace ShrincsGolfCandidate.S2769.Red.SignU
open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Red (asked asked_bind)
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2769.Red.Unsent4
open ShrincsGolfCandidate.S2769.BudU (FQ tag_FQ fq_ask fq_finish)
open ShrincsGolfCandidate.S2769.PkH

theorem read_congr {α : Type} {h h' : Hash} (p : OracleComp HashSpec α)
    (e : ∀ q ∈ asked h p, h q = h' q) : evalWithAnswerFn h p = evalWithAnswerFn h' p := by
  induction p using OracleComp.inductionOn with
  | pure => rfl
  | query_bind q g ih =>
    change ∀ x ∈ q :: asked h (g (h q)), h x = h' x at e
    change evalWithAnswerFn h (g (h q)) = evalWithAnswerFn h' (g (h' q))
    rw [← e q List.mem_cons_self]
    exact ih _ (fun x hx => e x (List.mem_cons_of_mem _ hx))

def fctx (g : GoodDigest) (tops : List (Node × Node)) (ds : List Nat) :=
  upCtx (ftsCtx g.pos.nat tops ds) (g.pos.uLog+2) 0 (htTree 0 g.pos.nat) (g.pos.leafAt 0)

/-- Only the message call changes under the carry permutation. -/
theorem mid_eq {h h' : Hash} (g : GoodDigest) (tops : List (Node × Node)) (ds : List Nat)
    (e : ∀ q, FQ g.pos.nat q → h q = h' q) {k : Nat} (hk : k < g.pos.uLog+2)
    (i n : Nat) (p : Node × Node) :
    Save.mid h (fctx g tops ds) k i n p = Save.mid h' (fctx g tops ds) k i n p := by
  have hp := (HTPos.nat_lt g.pos).trans (show 2^37 < 2^40 by decide)
  unfold Save.mid
  have ha : FQ g.pos.nat ((fctx g tops ds).ask k i n p.1 p.2) := by
    simp only [fctx,upCtx,if_neg hk.ne]
    exact fq_ask hp _ _ _ _ _ _ _
  rw [e _ ha]
  exact congrArg Prod.snd (eval_congr e (fq_finish hp tops ds k i _))

theorem update_eq {h h' : Hash} (g : GoodDigest) (tops : List (Node × Node)) (ds : List Nat)
    (e : ∀ q, FQ g.pos.nat q → h q = h' q) (x : VT) :
    ∀ k i, k < g.pos.uLog+2 →
      Save.update h (fctx g tops ds) k i x = Save.update h' (fctx g tops ds) k i x := by
  induction x with
  | low => intro k i hk; rw [Save.update,Save.update,mid_eq g tops ds e hk]
  | up _ _ _ _ il ir =>
    intro k i hk
    rw [Save.update,Save.update,mid_eq g tops ds e hk,il _ _ (by omega),ir _ _ (by omega)]

noncomputable def onPair (w : Plant) (g : GoodDigest) :=
  let p := posFin g.pos
  Save.pair (w.searchHash (.fts p)) (fctx g (ownerTops w.vals p) (g.ch.digits 0)) (g.pos.uLog+2)

variable {w : Plant} {pa : PrfTab} (hpa : pa ∈ support (prfGiven w))
  (pm : MsgTab) (raw : CtrTab) (base : Hash)
local notation "tab" => w.tab pa pm raw
local notation "oracle" => planted w.key tab base
local notation "seed" => skSeedOf w.key
local notation "P" => selected w.vals w.sr
local notation "W" => wordsOf w.vals w.sr raw

include hpa in
theorem tape_agree (f : WotsLeaf) :
    let h := unshift oracle (parentCarry w.vals w.sr f) f
    let a := w.searchHash f.sub
    ∀ q ∈ asked a (realU (skipOK f.l.val) w.vals f 0), a q = h q := by
  intro h a q hq
  have E := (Memo.realizes (fixedLeaf w.vals) (stream (w.sr f.sub)) (treeProg w.vals f.sub)).2
  change asked a (treeProg w.vals f.sub) = (treeRun w.vals (w.sr f.sub) f.sub).tape at E
  rw [treeProg,sub_up] at E
  change q ∈ asked a (realU (skipOK f.l.val) w.vals f 0) at hq
  rw [show asked a (realU (skipOK f.l.val) w.vals f 0) = _ from E] at hq
  change Memo.answer (fixedLeaf w.vals) (stream (w.sr f.sub))
    (callsOf w.vals (w.sr f.sub) f.sub) q = (encOffer (parentCarry w.vals w.sr f) f q).symm (oracle q)
  unfold Memo.answer
  cases eq : fixedLeaf w.vals q with
  | some x =>
    rw [enc_eq (fixed_tag eq)]
    exact (PlantU.fixed w.key tab base (by rw [Plant.tab_vals hpa]; exact eq)).symm
  | none =>
    have hm : q ∈ callsOf w.vals (w.sr f.sub) f.sub :=
      Memo.on_tape _ _ (treeProg w.vals f.sub) [] _ eq hq
    have hj : (callsOf (tab).vals ((tab).sr f.sub) f.sub)[(callsOf w.vals (w.sr f.sub) f.sub).idxOf q]? = some q := by
      rw [Plant.tab_vals hpa]; exact List.getElem?_idxOf hm
    have he := (PlantU.planted_srch w.key tab base hj).2 f (sub_up f)
    rw [Plant.tab_vals hpa, show (tab).sr = w.sr from rfl] at he
    rw [he,Equiv.symm_apply_apply]; rfl

include hpa in
theorem offered_memo (g : GoodDigest) {up : VT × VT}
    (hu : P (here g.pos 0) = some up) :
    offered oracle seed g (sibling g.pos 0 up) =
      (P (.fts (posFin g.pos))).map (onPair w g) := by
  let f := wotsLeafAt 0 g.pos
  let p := posFin g.pos
  let t := STree.fts p
  let a := w.searchHash t
  let h := unshift oracle (parentCarry w.vals w.sr f) f
  let tops := ownerTops w.vals p
  let A := accU (skipOK 0) 0 0
  let k := g.pos.uLog+2
  let c := fctx g tops (g.ch.digits 0)
  let d := fctx g tops []
  let run := fun z => fullU z A (ftsShape g.pos.uLog) k
  have ht := tape_agree hpa pm raw base f
  have ea := (Memo.realizes (fixedLeaf w.vals) (stream (w.sr t)) (treeProg w.vals t)).1
  change evalWithAnswerFn a (treeProg w.vals t) = P t at ea
  have ef : f.sub = t := sub_zero g.pos
  have et : t.up = some f := by rw [← ef,sub_up]
  rw [treeProg,et] at ea
  have ed : realU (skipOK f.l.val) w.vals f 0 = run d := by
    unfold realU ctxU
    rw [ef]
    simp only [t,p,ctxOf,STree.height,STree.shape,show (posFin g.pos).val = g.pos.nat from rfl,posULog_nat]
    rfl
  dsimp only at ht
  rw [ef,ed] at ht
  change ∀ q ∈ asked a (run d), a q = h q at ht
  rw [show evalWithAnswerFn a (realU (skipOK f.l.val) w.vals f 0) = _ from congrArg (evalWithAnswerFn a) ed] at ea
  have same (u : Hash) : Save.Same u c d := Save.fts u g tops k _ _
  have ea' : evalWithAnswerFn a (run c) = evalWithAnswerFn h (run c) :=
    read_congr _ (by rw [show asked a (run c) = asked a (run d) from
      (same a).full_tape (Save.fts_tape a g tops k _ _) _ _ _]; exact ht)
  have eq : evalWithAnswerFn h (run d) = P t := (read_congr _ ht).symm.trans ea
  rw [(replay hpa pm raw base).offered_eq g up hu]
  change (P t).map (Save.pair oracle c k) = (P t).map (Save.pair a c k)
  have ec : Save.pair oracle c k = Save.pair h c k := by
    have e : ∀ q, FQ g.pos.nat q → oracle q = h q := by
      intro q hq; unfold h unshift; rw [enc_eq (tag_FQ hq)]; rfl
    funext x
    exact Prod.ext (update_eq g tops _ e x.1 (k-1) 0 (by unfold k; omega))
      (update_eq g tops _ e x.2 (k-1) 1 (by unfold k; omega))
  rw [ec, ← eq, ← (same h).full, ← ea', (same a).full, ea,eq]

theorem Save.full_update (h : Hash) (c : Ctx) (x : VT) : ∀ k i, Full k x →
    Full k (Save.update h c k i x) := by
  induction x with
  | low => intro k i e; cases k <;> exact e
  | up _ _ _ _ il ir =>
    intro k i e
    cases k with
    | zero => exact e.elim
    | succ k => exact ⟨il k _ e.1,ir k _ e.2⟩

theorem Save.sub_update (h : Hash) (c : Ctx) (p : VT × VT) {H : Nat} :
    ∀ n k i : Nat, k+n+1 = H → i < 2^(H-k) →
    subAt H (Save.pair h c H p) k i = (subAt H p k i).map (Save.update h c k i)
  | 0,k,i,hk,hi => by
    rw [show H-k = 1 by omega] at hi
    rw [sub_top _ hk, sub_top _ hk, Save.pair, show H-1 = k by omega]
    interval_cases i <;> rfl
  | n+1,k,i,hk,hi => by
    have hu : i/2 < 2^(H-(k+1)) := by
      rw [show H-k = H-(k+1)+1 by omega, pow_succ] at hi; omega
    rw [sub_step _ (by omega),sub_step p (by omega),sub_update h c p n (k+1) _ (by omega) hu]
    cases subAt H p (k+1) (i/2) with
    | none => rfl
    | some x =>
      cases x with
      | low => rfl
      | up =>
        simp only [Option.map_some,Option.bind_some,Save.update,kid,Nat.add_sub_cancel]
        split
        · rename_i h; rw [Nat.testBit_zero,decide_eq_true_eq] at h
          rw [show 2*(i/2)+1 = i by omega]
        · rename_i h; rw [Nat.testBit_zero,decide_eq_true_eq] at h
          rw [show 2*(i/2) = i by omega]

theorem fits_unsent {v : CircuitVals} {f : WotsLeaf} {a : Nat → BitVec 256} {p : VT × VT}
    (he : pairU (skipOK f.l.val) v a f = some p) : FitsPair f.sub.shape p := by
  have e := (Memo.realizes (fixedLeaf v) a (realU (skipOK f.l.val) v f 0)).1.trans he
  unfold realU at e
  exact fitsPair_good (Signer.fullU_good _ _ _ _ _ _ e).1

theorem selected_complete {p : VT × VT} (g : GoodDigest)
    (hp : P (.fts (posFin g.pos)) = some p) : Complete (g.pos.uLog+2) p := by
  let f := wotsLeafAt 0 g.pos
  have he : pairU (skipOK f.l.val) w.vals (stream (w.sr f.sub)) f = some p := by
    rw [← pairA_some (sub_up f),show f.sub = _ from sub_zero g.pos]; exact hp
  have fit := fits_unsent he
  rw [show f.sub = _ from sub_zero g.pos,STree.shape,show (posFin g.pos).val = g.pos.nat from rfl,posULog_nat] at fit
  exact fts_complete (by unfold HTPos.uLog; omega) fit

theorem complete_open {p : VT × VT} (g : GoodDigest) (hp : P (.fts (posFin g.pos)) = some p) :
    Complete (g.pos.uLog+2) (onPair w g p) :=
  ⟨Save.full_update _ _ _ _ _ (selected_complete g hp).1,
   Save.full_update _ _ _ _ _ (selected_complete g hp).2⟩

theorem sel_at {p : VT × VT} (g : GoodDigest) (hp : P (.fts (posFin g.pos)) = some p) (k i : Nat) :
    w.selected (.fts (posFin g.pos)) k i = subAt (g.pos.uLog+2) p k i := by
  unfold selected at hp
  rw [Plant.selected,chosenA,hp,STree.height,show (posFin g.pos).val = g.pos.nat from rfl,posULog_nat]; rfl

theorem upper_at {p : VT × VT} (g : GoodDigest) (hp : P (.fts (posFin g.pos)) = some p)
    (k i : Nat) (hk : k < g.pos.uLog) (hi : i < 2^(g.pos.uLog-k)) :
    valAt (g.pos.uLog+2) (onPair w g p) (k+2) i =
      ((w.selected (.fts (posFin g.pos)) (k+2) i).map VT.val).getD 0 := by
  rw [sel_at g hp, valAt, onPair]
  rw [Save.sub_update _ _ _ (g.pos.uLog-1-k) _ _ (by omega) (by rwa [Nat.add_sub_add_right])]
  cases subAt (g.pos.uLog+2) p (k+2) i <;> simp only [Option.map_none,Option.map_some,Save.val]

theorem tops_at {p : VT × VT} (g : GoodDigest) (hp : P (.fts (posFin g.pos)) = some p) :
    let t := STree.fts (posFin g.pos)
    let nd := fun i => ((w.selected t (g.pos.uLog-1+2) i).map VT.val).getD 0
    nodesOf (onPair w g p) = (nd 0,nd 1) := by
  have hu : 0 < g.pos.uLog := by unfold HTPos.uLog; omega
  have ht : g.pos.uLog-1+2+1 = g.pos.uLog+2 := by omega
  dsimp only
  rw [sel_at g hp,sel_at g hp,sub_top _ ht,sub_top _ ht]
  cases p
  simp only [nodesOf,onPair,Save.pair,Prod.map_apply,Save.val]
  rfl

theorem low_inputs (v : CircuitVals) (pos : PosN) {i : Nat} (hi : i < 4 * posU pos.val)
    (x mid : Node) (n : Nat) :
    madeOf v (.fts pos) 0 i (.low x n mid) = some (n, (ownerTops v pos).getD i 0) := by
  rw [madeOf, STree.inputs, dif_pos ⟨rfl,hi⟩,ownerTops,List.getD_eq_getElem _ _ (by simpa using hi),
    List.getElem_map,List.getElem_finRange]; rfl

theorem nonce_at {p : VT × VT} (g : GoodDigest) (hp : P (.fts (posFin g.pos)) = some p)
    (i : Nat) (hi : i < 4 * posU (posFin g.pos).val) :
    nonAt (g.pos.uLog+2) (onPair w g p) 0 i =
      ((w.input (.fts (posFin g.pos)) 0 i).map Prod.fst).getD 0 := by
  obtain ⟨x,n,m,e⟩ := (selected_complete g hp).low (by omega) i
  have h : i < 2^(g.pos.uLog+2-0) := by
    rw [posU_nat] at hi
    rw [Nat.sub_zero,pow_add,Nat.mul_comm]; exact hi
  rw [Plant.input,sel_at g hp, e, Option.bind_some,low_inputs _ _ hi,nonAt,onPair]
  rw [Save.sub_update _ _ _ (g.pos.uLog+1) _ _ (by omega) h,e]; rfl

theorem saved_quarter (h : Hash) (g : GoodDigest) (tops : List (Node × Node)) (o i n : Nat)
    (hi : i < 4) :
    Save.mid h (fctx g tops (g.ch.digits 0)) 0 (4*o+i) n
      ((fctx g tops (g.ch.digits 0)).lv 0 (4*o+i)) =
    evalWithAnswerFn h (ftsChainM (posFin g.pos).val 0 o 1 i 0 (cap 0 1 - (g.ch.digits 0).getD 1 0)
      (chainNodeOf (h ((STree.fts (posFin g.pos)).ask 0 (4*o+i) n
        (tops.getD (4*o+i) 0).1 (tops.getD (4*o+i) 0).2)))) := by
  generalize he : tops.getD (4*o+i) 0 = z
  have E : (fctx g tops (g.ch.digits 0)).lv 0 (4*o+i) = z := he
  rw [E]
  change (evalWithAnswerFn h (ftsChainSaveM g.pos.nat 0 ((4*o+i)/4) 1 ((4*o+i)%4)
    ((g.ch.digits 0).getD 1 0) _)).2 = _
  rw [ftsChainSaveM,evalWithAnswerFn_bind,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
  dsimp only
  rw [show (4*o+i)/4 = o by omega, show (4*o+i)%4 = i by omega]
  rfl


theorem guard_read {w : Plant} {p : PosN} {o d i n k j : Nat} {ab : Node × Node} (st : Nat)
    (ek : 1-d = k) (ej : 2^(d+1)*o+i = j) (h : w.input (.fts p) k j = some (n,ab)) :
    (w.guardAt p o d i st).getD 0 = evalWithAnswerFn (w.searchHash (.fts p))
      (ftsChainM p.val 0 o d i 0 st (chainNodeOf (w.searchHash (.fts p)
        ((STree.fts p).ask k j n ab.1 ab.2)))) := by
  rw [Plant.guardAt,Plant.start,ek,ej,h]
  rfl

theorem idx_lt {o U i : Nat} (ho : o < U) (hi : i < 4) : 4*o+i < 4*U := by omega

theorem quarter_at {p : VT × VT} (g : GoodDigest) (hp : P (.fts (posFin g.pos)) = some p)
    (o i : Nat) (ho : o < posU (posFin g.pos).val) (hi : i < 4) :
    midAt (g.pos.uLog+2) (onPair w g p) 0 (4*o+i) =
    (w.guardAt (posFin g.pos) o 1 i (cap 0 1 - (g.ch.digits 0).getD 1 0)).getD 0 := by
  obtain ⟨x,n,m,e⟩ := (selected_complete g hp).low (by omega) (4*o+i)
  have hl := idx_lt ho hi
  have h : 4*o+i < 2^(g.pos.uLog+2-0) := by
    rw [posU_nat] at hl
    rw [Nat.sub_zero,pow_add,Nat.mul_comm (2^g.pos.uLog)]; exact hl
  have hlw : w.input (.fts (posFin g.pos)) 0 (4*o+i) =
      some (n,(ownerTops w.vals (posFin g.pos)).getD (4*o+i) 0) := by
    rw [Plant.input,sel_at g hp,e,Option.bind_some,low_inputs _ _ hl]
  rw [guard_read (o := o) (i := i) (d := 1) _ rfl rfl hlw,midAt,onPair,Save.sub_update _ _ _ (g.pos.uLog+1) _ _ (by omega) h,e]
  simp only [Option.map_some,Option.getD_some,Save.update,VT.mid]
  exact saved_quarter (w.searchHash (.fts (posFin g.pos))) g (ownerTops w.vals (posFin g.pos)) o i n hi

theorem half_at {p : VT × VT} (g : GoodDigest) (hp : P (.fts (posFin g.pos)) = some p)
    (o i : Nat) (ho : o < posU (posFin g.pos).val) (hi : i < 2) :
    midAt (g.pos.uLog+2) (onPair w g p) 1 (2*o+i) =
    (w.guardAt (posFin g.pos) o 0 i (cap 0 0 - (g.ch.digits 0).getD 0 0)).getD 0 := by
  obtain ⟨x,l,r,m,e⟩ := (selected_complete g hp).up (k := 1) (by omega) (by omega) (2*o+i)
  have h : 2*o+i < 2^(g.pos.uLog+2-1) := by
    rw [posU_nat,HTPos.U] at ho
    rw [show g.pos.uLog+2-1 = g.pos.uLog+1 by omega,pow_succ]; omega
  rw [Plant.guardAt,Plant.start,Plant.input,show 2^(0+1)*o+i = 2*o+i from rfl,
    show 1-0 = 1 from rfl,sel_at g hp,e,Option.bind_some,madeOf,
    midAt,onPair,Save.sub_update _ _ _ g.pos.uLog _ _ (by omega) h,e]
  simp only [Option.map_some,Option.getD_some,Save.update,VT.mid,Save.mid,fctx,upCtx,
    ftsCtx,STree.ask,
    show (2*o+i)/2 = o by omega, show (2*o+i)%2 = i by omega,
    ftsChainSaveM,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
  rfl

theorem guard_edge (w : Plant) (g : GoodDigest) (d k : Nat) (hd : d < 2)
    (hk : 2^(roundL 0 - 1 - d) = k) :
    edgeOut w g 0 d = (w.guardAt (posFin g.pos) (g.owner 0) d (g.ch.leaf 0 / k ^^^ 1)
      (cap 0 d - (g.ch.digits 0).getD d 0)).getD 0 := by
  rw [edgeOut,if_pos ⟨rfl,hd⟩,hk]

theorem saved_path {u : Nat} {p : VT × VT} (hc : Complete (u+2) p) (hu : 0 < u)
    (o x : Nat) (hf : x < 16) :
    let s := saved p (route (u+2) (4*o+x/4))
    [s.getD 1 0,s.getD 0 0] = [midAt (u+2) p 1 (2*o+(x/8 ^^^ 1)),midAt (u+2) p 0 (4*o+(x/4 ^^^ 1))] := by
  have h1 : (4*o+x/4 ^^^ 1) = 4*o+(x/4 ^^^ 1) := by rw [xor_one,xor_one]; split_ifs <;> omega
  have h2 : ((4*o+x/4)/2 ^^^ 1) = 2*o+(x/8 ^^^ 1) := by rw [xor_one,xor_one]; split_ifs <;> omega
  have s := hc.save_step (k := 0) (by omega) (4*o+x/4)
  rw [hc.save_step (k := 1) (by omega),h1,h2,Nat.sub_zero] at s
  dsimp only
  rw [s]
  rfl

theorem owner_zero (g : GoodDigest) : g.owner 0 < posU (posFin g.pos).val := by
  rw [posU_nat]
  exact S2769.owner_lt_nOwners (Corr.U_pos _) g.ch 0 (by decide)

theorem choice_zero (g : GoodDigest) : g.ch.leaf 0 < 16 :=
  choice_leaf_lt g.ch (r := 0) (by decide)

theorem saved_at {p : VT × VT} (g : GoodDigest) (hp : P (.fts (posFin g.pos)) = some p) :
    let s := saved (onPair w g p) (route (g.pos.uLog+2) (4*g.owner 0 + g.ch.leaf 0 / 4))
    [s.getD 1 0,s.getD 0 0] = [edgeOut w g 0 0,edgeOut w g 0 1] := by
  have hi : g.ch.leaf 0 / 4 ^^^ 1 < 4 := S2795.Red.xor_one_lt (n := 2) (Nat.div_lt_of_lt_mul (choice_zero g))
  have hj : g.ch.leaf 0 / 8 ^^^ 1 < 2 := S2795.Red.xor_one_lt (n := 1) (Nat.div_lt_of_lt_mul (choice_zero g))
  dsimp only
  rw [saved_path (complete_open g hp) (by unfold HTPos.uLog; omega) _ _ (choice_zero g),
    quarter_at g hp _ _ (owner_zero g) hi,half_at g hp _ _ (owner_zero g) hj,
    guard_edge w g 0 8 (by decide) (by decide),guard_edge w g 1 4 (by decide) (by decide)]

theorem edge_list (w : Plant) (g : GoodDigest) :
    [edgeOut w g 0 0,edgeOut w g 0 1] ++ staticRows w.vals g 15 =
      (List.range 15).flatMap fun r => (List.range (roundL r)).map (edgeOut w g r) := by
  unfold staticRows
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons, ← List.append_assoc]
  refine congrArg₂ List.append ?_ ?_
  · have split4 (f a : Nat → Node) (h2 : a 2 = f 2) (h3 : a 3 = f 3) :
        [f 0,f 1] ++ ((List.range (roundL 0)).drop (if (0:Nat) = 0 then 2 else 0)).map a =
          (List.range (roundL 0)).map f := by
      change [f 0,f 1,a 2,a 3] = [f 0,f 1,f 2,f 3]
      rw [h2,h3]
    apply split4 <;> symm <;> rw [edgeOut,if_neg (by decide)]
  · rw [List.flatMap_map,List.flatMap_map,List.flatMap_def,List.flatMap_def]
    refine congrArg List.flatten (List.map_congr_left fun r _ => ?_)
    simp only [Nat.succ_ne_zero,if_false,List.drop_zero]
    exact List.map_congr_left fun d _ => (if_neg (fun e => Nat.succ_ne_zero _ e.1) : edgeOut w g r.succ d = _).symm

theorem open_eq (g : GoodDigest) (p : VT × VT) (guard : Node) (es : List Node) :
    let bs := route g.pos.uLog (g.owner 0) ++ route 2 (g.ch.leaf 0 / 4)
    let s := saved p bs
    openFts g p guard es = ⟨nodesOf p,guard,[s.getD 1 0,s.getD 0 0] ++ es,
      (openPair p bs).1.drop 2,(openPair p bs).2⟩ := by
  dsimp only [openFts]
  generalize route g.pos.uLog (g.owner 0) ++ route 2 (g.ch.leaf 0 / 4) = bs
  cases bs <;> rfl

theorem fts_open {p : VT × VT} (g : GoodDigest) (hp : P (.fts (posFin g.pos)) = some p) :
    openFts g (onPair w g p) (sentGuard w.vals g) (staticRows w.vals g 15) = ftsOut w g := by
  let o := g.owner 0
  let q := g.ch.leaf 0 / 4
  let H := g.pos.uLog + 2
  have ho : o < posU (posFin g.pos).val := owner_zero g
  have hq : q < 4 := Nat.div_lt_of_lt_mul (choice_zero g)
  have hc := complete_open g hp
  have path := hc.upper o q hq
  have hv : ∀ j ∈ List.range g.pos.uLog, valAt H (onPair w g p) (j+2) (o/2^j ^^^ 1) =
      ((w.selected (.fts (posFin g.pos)) (j+2) (o/2^j ^^^ 1)).map VT.val).getD 0 := by
    intro j hj
    have hj := List.mem_range.1 hj
    apply upper_at g hp j _ hj
    have hu : o < 2 ^ g.pos.uLog := by rw [posU_nat] at ho; exact ho
    have hb : o/2^j < 2^(g.pos.uLog-j) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,Nat.sub_add_cancel hj.le]
      exact hu
    rw [show g.pos.uLog-j = g.pos.uLog-j-1+1 by omega,pow_succ'] at hb ⊢
    exact S2795.Red.xor_one_lt hb
  have hs := saved_at g hp
  dsimp only at hs
  have ep : (openPair (onPair w g p) (route H (4*o+q))).2 =
      ((w.input (.fts (posFin g.pos)) 0 (4*o+q)).map Prod.fst).getD 0 :=
    (congrArg Prod.snd (hc.path o q hq)).trans (nonce_at g hp _ (idx_lt ho hq))
  have ha := path.trans (List.map_congr_left hv)
  rw [open_eq,quarter_route _ _ _ hq]
  rw [hs,edge_list,tops_at g hp,ha,ep]
  rw [ftsOut,sentGuard]

end ShrincsGolfCandidate.S2769.Red.SignU
