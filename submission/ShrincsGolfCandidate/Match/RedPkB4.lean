-- Modified 2026-12-18 by Kasimir for paired digest acceptance and the revised leaf row.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.RedPkB1
import ShrincsGolfCandidate.Match.RedPkHTree
set_option debug.skipKernelTC true

/-! The static part of the F signature. The first three siblings are
supplied separately by the winning guard paths. -/
namespace ShrincsGolfCandidate.S2769.Red.SignU
open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Red (getD_map_range eval_seqM_range)

theorem owner_bound (g : PairedVerify.Item) {r : Nat} (hr : r < 15) :
    g.owner r < nOwners (posU (posFin g.pos).val) r := by
  rw [posU_nat]; exact S2769.owner_lt_nOwners (Corr.U_pos _) g.ch r hr

theorem climb_edges {v : CircuitVals} {h : Hash} (ha : PkACD.SiteAgrees h v)
    (g : PairedVerify.Item) (r : Nat) (hr : r < 15) :
    let ow : OwnerN (posFin g.pos).val r := ⟨g.owner r, owner_bound g hr⟩
    ∀ d (hd : d < roundL r), (if r = 0 then 3 else 0) ≤ d →
      (evalWithAnswerFn h (ftsClimbM (posU (posFin g.pos).val) g.pos.nat r (g.owner r) (g.ch.leaf r) (g.c.digitsAt (posU (posFin g.pos).val) r) (d+1)
        (edgeRow v (posFin g.pos) ⟨r,hr⟩ ow ⟨d,hd⟩))).2 =
      ((List.range (d+1)).drop (if r = 0 then 3 else 0)).map (staticEdge v g r) := by
  intro ow d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hs
    have hh : (g.c.digitsAt (posU (posFin g.pos).val) r).getD d 0 ≤
        CodeW.capAt (posU (posFin g.pos).val) (g.owner r) r d := by
      rw [posU_nat]; exact CodeW.View.digitAt_le g.pos.U g.c hr d
    have he := eval_edgeRow ha (posFin g.pos) ⟨r,hr⟩ ow ⟨d,hd⟩ _ hh
      (fun hr' => by change r = 0 at hr'; rw [if_pos hr'] at hs; exact hs)
    have hi := Corr.idx_lt (choice_leaf_lt g.ch hr) hd
    have ed : edgeVal v (posFin g.pos) ⟨r,hr⟩ ow ⟨d,hd⟩
        (g.ch.leaf r / 2 ^ (roundL r - 1 - d) ^^^ 1) (CodeW.capAt (posU (posFin g.pos).val) (g.owner r) r d - (g.c.digitsAt (posU (posFin g.pos).val) r).getD d 0) =
        staticEdge v g r d := by
      unfold staticEdge edgeVal
      rw [dif_pos ⟨hi,Nat.sub_le _ _⟩, dif_pos ⟨hr, owner_bound g hr, hd, hi⟩]
      rfl
    dsimp only [ow] at he
    erw [ftsClimbM,evalWithAnswerFn_bind,he]
    dsimp only
    rw [getD_map_range _ _ hi, List.range_succ, List.drop_append_of_le_length (by simpa using hs),
      List.map_append,List.map_singleton]
    split
    · rename_i stop
      have eq : d = (if r = 0 then 3 else 0) := by split_ifs at * <;> omega
      rw [evalWithAnswerFn_pure,List.drop_eq_nil_of_le (by rw [List.length_range,eq])]
      exact congrArg (fun x => [x]) ed
    · rename_i more
      have hb : (if r = 0 then 3 else 0) < d := by split_ifs at * <;> omega
      obtain _|d := d
      · omega
      have hn := row_succ ha (posFin g.pos) ⟨r,hr⟩ ow d hd (fun hr' => by
        change r = 0 at hr'; rw [if_pos hr'] at hb; exact hb)
      unfold rowEnds at hn
      dsimp only [ow] at hn
      rw [List.map_map]
      dsimp only [Function.comp_def]
      erw [evalWithAnswerFn_bind, hn, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      exact congrArg₂ List.append (ih d (by omega) (by omega) (by omega)) (congrArg (fun x => [x]) ed)

variable (sk : SecretKey) (t : HTab) (base : Hash)
local notation "oracle" => planted sk t base
local notation "seed" => skSeedOf sk

theorem own_edges (g : PairedVerify.Item) (r : Nat) (hr : r < 15) (tops : List (Node × Node))
    (ht : r < 14 → tops = rows t.vals (posFin g.pos) (r+1)) :
    (PairedVerify.own oracle seed g r tops (g.owner r)).2.2 =
      ((List.range (roundL r)).drop (if r = 0 then 3 else 0)).map (staticEdge t.vals g r) := by
  let ss := Corr.rowSeeds oracle seed (PairedVerify.old g) r
  have hg : r = 14 → GuardStarts t.vals (posFin g.pos) ss := fun he => by
    unfold ss Corr.rowSeeds; rw [if_pos he]; exact seeds sk t base _
  have he : r = 14 → (g.c.digitsAt (posU (posFin g.pos).val) r).getD 2 0 ≤ 17 := fun he => by
    have H := CodeW.View.digitAt_le (posU (posFin g.pos).val) g.c hr 2
    rw [he] at H ⊢; exact H
  have hl := leaves (PlantU.sites sk t base) (posFin g.pos) ⟨r,hr⟩ ⟨_,owner_bound g hr⟩
    tops ss ((g.c.digitsAt (posU (posFin g.pos).val) r).getD 2 0) hg he ht
  have hc := climb_edges (PlantU.sites sk t base) g r hr _ (bottom ⟨r,hr⟩).isLt (cutoff_le ⟨r,hr⟩)
  rw [bottom_succ] at hc
  rw [PairedVerify.own, Corr.eval_owner]
  dsimp only [Corr.lvs]
  simp only [posU_nat] at hl hc
  erw [hl]
  exact hc

theorem next_tops (g : PairedVerify.Item) (r : Nat) (hr : r < 15) (h0 : 0 < r)
    (tops : List (Node × Node)) (ht : r < 14 → tops = rows t.vals (posFin g.pos) (r+1)) :
    PairedVerify.nextTops oracle seed g r tops = rows t.vals (posFin g.pos) r := by
  have e := owner_row sk t base g r hr tops ht
  dsimp only at e
  rw [eval_seqM_range,blocks_pos _ _ _ h0] at e
  exact e

def staticRows (v : CircuitVals) (g : PairedVerify.Item) (n : Nat) :=
  (List.range n).flatMap fun r =>
    ((List.range (roundL r)).drop (if r = 0 then 3 else 0)).map (staticEdge v g r)

theorem all_edges (g : PairedVerify.Item) : ∀ n ≤ 15, ∀ tops : List (Node × Node),
    (n < 15 → tops = rows t.vals (posFin g.pos) n) →
    (evalWithAnswerFn oracle (PairedVerify.signRounds seed g n tops)).2.2 = staticRows t.vals g n := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ r ih =>
    intro hr tops ht
    have hh := fun h : r < 14 => ht (by omega)
    rw [PairedVerify.rounds_succ _ _ _ hr]
    dsimp only
    rw [own_edges sk t base g r hr tops hh,staticRows,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    refine congrArg (· ++ _) ?_
    by_cases hz : r = 0
    · subst r; rfl
    · exact ih (by omega) _ (fun _ => next_tops sk t base g r hr (Nat.pos_of_ne_zero hz) tops hh)

def sentGuard (v : CircuitVals) (g : PairedVerify.Item) :=
  guardVal v (posFin g.pos) (g.owner 14) (g.ch.leaf 14) (17 - (g.c.digitsAt g.pos.U 14).getD 2 0)

theorem final_guard (g : PairedVerify.Item) :
    (evalWithAnswerFn oracle (PairedVerify.signRounds seed g ROUNDS [])).2.1 = sentGuard t.vals g := by
  have ho : g.owner 14 < 512 := owner_bound g (r := 14) (by decide)
  have hx : g.ch.leaf 14 < 4 := choice_leaf_lt g.ch (r := 14) (by decide)
  have he : (g.c.digitsAt g.pos.U 14).getD 2 0 ≤ 17 := CodeW.View.digitAt_le g.pos.U g.c (r := 14) (by decide) 2
  have e0 : (Corr.rowSeeds oracle seed (PairedVerify.old g) 14).getD (4*g.owner 14 + g.ch.leaf 14) 0 =
      guardVal t.vals (posFin g.pos) (g.owner 14) (g.ch.leaf 14) 0 := by
    unfold guardVal Corr.rowSeeds PairedVerify.old
    rw [dif_pos ⟨ho,hx,Nat.zero_le _⟩, if_pos rfl]
    exact seeds sk t base (posFin g.pos) ⟨_,ho⟩ ⟨_,hx⟩
  rw [show ROUNDS = 14+1 from rfl, PairedVerify.rounds_succ _ _ _ (r := 14) (by decide)]
  dsimp only [if_pos rfl, PairedVerify.own]
  rw [Corr.eval_owner]
  simp only [Corr.lvs,ftsLeavesM,if_true]
  rw [eval_seqM_range,getD_map_range _ _ hx,e0,ftsChainSaveM,evalWithAnswerFn_bind,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
  have hf := eval_guardChain (PlantU.sites sk t base) (posFin g.pos) _ _ ho hx (17 - (g.c.digitsAt g.pos.U 14).getD 2 0) 0 (by omega)
  rw [Nat.zero_add] at hf
  exact hf

end ShrincsGolfCandidate.S2769.Red.SignU

/-! Saving a different guard step preserves the complete list of reads,
including the repeated suffix after a merge. -/
namespace ShrincsGolfCandidate.S2769.Red.SignU.Save
open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Red (asked asked_bind asked_pure asked_hQuery)
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)

variable {h : Hash} {c d : Ctx}

def Tape (h : Hash) (M : Change) (n n' : Next) : Prop :=
  ∀ s, asked h (n' (M.state s)) = asked h (n s)

theorem fill_tape {L R : Change} {nl nl' nr nr' : Next}
    (hl : Step h L nl nl') (hr : Step h R nr nr') (al : Tape h L nl nl') (ar : Tape h R nr nr')
    (b : Nat) : ∀ fuel H, asked h (fillM b nl' nr' fuel (queue L R H)) =
      asked h (fillM b nl nr fuel H) := by
  intro fuel
  induction fuel with
  | zero => intro H; simp [fillM]
  | succ n ih =>
    intro H
    rw [fillM, fillM]
    simp only [show (queue L R H).q = H.q.map (Prod.map L.tree R.tree) from rfl, List.isEmpty_map,
      show (queue L R H).xs.length = H.xs.length from List.length_map _,
      show (queue L R H).ys.length = H.ys.length from List.length_map _]
    split
    · simp
    split
    · rw [asked_bind, asked_bind, show (queue L R H).l = L.state H.l from rfl, hl,al]
      rcases evalWithAnswerFn h (nl H.l) with ⟨_ | x, s⟩
      · simp only [Prod.map_apply, Option.map, asked_pure]
      · dsimp only [Prod.map_apply, Option.map]
        rw [← ih]
        simp only [queue, List.map_append, List.map_singleton, left]
    · rw [asked_bind, asked_bind, show (queue L R H).r = R.state H.r from rfl, hr,ar]
      rcases evalWithAnswerFn h (nr H.r) with ⟨_ | y, s⟩
      · simp only [Prod.map_apply, Option.map, asked_pure]
      · dsimp only [Prod.map_apply, Option.map]
        rw [← ih]
        simp only [queue, List.map_append, List.map_singleton, right]

def TraceEq (h : Hash) (c d : Ctx) : Prop :=
  ∀ k i a, asked h (c.finish k i a) = asked h (d.finish k i a)

theorem Same.pull_tape (e : Same h c d) (a : TraceEq h c d) (t : Tr) (k i : Nat) :
    Tape h (changeAt h c k i) (nextM d t k i) (nextM c t k i) := by
  induction t generalizing k i with
  | tip r =>
    intro s
    cases s with
    | join => simp only [changeAt, state, nextM, asked_pure]
    | tip seen =>
      simp only [changeAt, state, nextM]
      split
      · simp only [asked_bind,asked_hQuery,asked_pure,evalWithAnswerFn_hQuery,e.ask,e.lv,a _ _ _]
      · simp
  | join b n tl tr il ir =>
    intro s
    cases s with
    | tip => simp only [changeAt, state, nextM, asked_pure]
    | join seen l r xs ys q =>
      let H : Half := ⟨l,r,xs,ys,q⟩
      have ef := fill (e.pull tl (k-1) (2*i)) (e.pull tr (k-1) (2*i+1)) b (tl.cap + tr.cap) H
      have af := fill_tape (e.pull tl (k-1) (2*i)) (e.pull tr (k-1) (2*i+1))
        (il _ _) (ir _ _) b (tl.cap + tr.cap) H
      dsimp only [queue, changeAt, H] at ef af
      simp only [changeAt, state, nextM]
      split
      · rw [asked_bind, asked_bind, ef, af]
        generalize evalWithAnswerFn h (fillM _ _ _ _ _) = res
        rcases res with ⟨u,l',r',xs',ys',_ | ⟨⟨x,y⟩,qs⟩⟩ <;> cases u <;>
          simp only [Prod.map_apply, queue, id_eq, List.map_cons, List.map_nil, asked_bind,
            asked_pure, asked_hQuery, evalWithAnswerFn_hQuery, val, e.ask, a _ _ _]
      · simp

theorem Same.offers_tape (e : Same h c d) (a : TraceEq h c d)
    (A : Judge) (b : Nat) (tl tr : Tr) (k : Nat) :
    ∀ n j H, asked h (tryM c A restU b tl tr k n j
      (queue (changeAt h c (k-1) 0) (changeAt h c (k-1) 1) H)) =
    asked h (tryM d A restU b tl tr k n j H) := by
  intro n
  induction n with
  | zero => intro j H; simp [tryM]
  | succ n ih =>
    intro j H
    rw [tryM, tryM, asked_bind, asked_bind,
      fill (e.pull tl (k-1) 0) (e.pull tr (k-1) 1),
      fill_tape (e.pull tl (k-1) 0) (e.pull tr (k-1) 1)
        (e.pull_tape a _ _ _) (e.pull_tape a _ _ _)]
    generalize evalWithAnswerFn h (fillM _ _ _ _ _) = res
    rcases res with ⟨u,l,r,xs,ys,_ | ⟨⟨x,y⟩,qs⟩⟩
    · simp only [Prod.map_apply, queue, List.map_nil, restU, asked_pure]
    · simp only [Prod.map_apply, queue, List.map_cons, changeAt, asked_bind,
        val, e.ask, asked_hQuery]
      split
      · rw [asked_pure,asked_pure]
      split
      · rw [asked_pure]
      rw [← ih _ ⟨l,r,xs,ys,qs⟩]
      rfl

theorem Same.full_tape (e : Same h c d) (a : TraceEq h c d) (A : Judge) (t : Tr) (k : Nat) :
    asked h (fullU c A t k) = asked h (fullU d A t k) := by
  cases t with
  | tip => simp [fullU, searchU]
  | join b n tl tr =>
    have he := e.offers_tape a A b tl tr k n SKIP_K ⟨St.init tl, St.init tr, [], [], []⟩
    simp only [queue, changeAt, initial, List.map_nil] at he
    exact he

theorem chain_tape (h : Hash) (p o d i : Nat) : ∀ a s b x,
    asked h (ftsChainM p 0 o d i s (a+b) x) =
    asked h (ftsChainM p 0 o d i s a x) ++
      asked h (ftsChainM p 0 o d i (s+a) b (evalWithAnswerFn h (ftsChainM p 0 o d i s a x))) := by
  intro a
  induction a with
  | zero => simp [ftsChainM]
  | succ a ih =>
    intro s b x
    rw [Nat.succ_add, ftsChainM, ftsChainM, asked_bind, asked_bind, evalWithAnswerFn_bind, ih,
      List.append_assoc, show s+1+a = s+(a+1) by omega]

theorem save_tape (h : Hash) (p o d i e : Nat) (he : e ≤ cap 0 d) (x : Node) :
    asked h (ftsChainSaveM 16 p 0 o d i e x) = asked h (ftsChainM p 0 o d i 0 (cap 0 d) x) := by
  have hh := chain_tape h p o d i (cap 0 d - e) 0 e x
  rw [Nat.sub_add_cancel he, Nat.zero_add] at hh
  rw [ftsChainSaveM, show CodeW.capAt 16 o 0 d = cap 0 d from rfl, asked_bind, asked_bind, asked_pure, List.append_nil, hh]

theorem fts_tape (h : Hash) (g : PairedVerify.Item) (tops : List (Node × Node)) (k tree lf : Nat) :
    TraceEq h (upCtx (ftsCtx g.pos.nat tops (PairedVerify.digits PairedVerify.books g 0)) k 0 tree lf)
      (upCtx (ftsCtx g.pos.nat tops []) k 0 tree lf) := by
  intro j i a
  match j with
  | 0 =>
    exact (save_tape h g.pos.nat (i/8) 2 (i%8) _ (PairedVerify.head_bound g 2) (chainNodeOf a)).trans
      (save_tape _ _ _ _ _ 0 (Nat.zero_le _) _).symm
  | 1 =>
    exact (save_tape h g.pos.nat (i/4) 1 (i%4) _ (PairedVerify.head_bound g 1) (chainNodeOf a)).trans
      (save_tape _ _ _ _ _ 0 (Nat.zero_le _) _).symm
  | 2 =>
    exact (save_tape h g.pos.nat (i/2) 0 (i%2) _ (PairedVerify.head_bound g 0) (chainNodeOf a)).trans
      (save_tape _ _ _ _ _ 0 (Nat.zero_le _) _).symm
  | _ + 3 => rfl

end ShrincsGolfCandidate.S2769.Red.SignU.Save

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

def fctx (g : PairedVerify.Item) (tops : List (Node × Node)) (ds : List Nat) :=
  upCtx (ftsCtx g.pos.nat tops ds) (g.pos.uLog+3) 0 (htTree 0 g.pos.nat) (g.pos.leafAt 0)

/-- Only the message call changes under the carry permutation. -/
theorem mid_eq {h h' : Hash} (g : PairedVerify.Item) (tops : List (Node × Node)) (ds : List Nat)
    (e : ∀ q, FQ g.pos.nat q → h q = h' q) {k : Nat} (hk : k < g.pos.uLog+3)
    (i n : Nat) (p : Node × Node) :
    Save.mid h (fctx g tops ds) k i n p = Save.mid h' (fctx g tops ds) k i n p := by
  have hp := (HTPos.nat_lt g.pos).trans (show 2^37 < 2^40 by decide)
  unfold Save.mid
  have ha : FQ g.pos.nat ((fctx g tops ds).ask k i n p.1 p.2) := by
    simp only [fctx,upCtx,if_neg hk.ne]
    exact fq_ask hp _ _ _ _ _ _ _
  rw [e _ ha]
  exact congrArg Prod.snd (eval_congr e (fq_finish hp tops ds k i _))

theorem update_eq {h h' : Hash} (g : PairedVerify.Item) (tops : List (Node × Node)) (ds : List Nat)
    (e : ∀ q, FQ g.pos.nat q → h q = h' q) (x : VT) :
    ∀ k i, k < g.pos.uLog+3 →
      Save.update h (fctx g tops ds) k i x = Save.update h' (fctx g tops ds) k i x := by
  induction x with
  | low => intro k i hk; rw [Save.update,Save.update,mid_eq g tops ds e hk]
  | up _ _ _ _ il ir =>
    intro k i hk
    rw [Save.update,Save.update,mid_eq g tops ds e hk,il _ _ (by omega),ir _ _ (by omega)]

noncomputable def onPair (w : Plant) (g : PairedVerify.Item) :=
  let p := posFin g.pos
  Save.pair (w.searchHash (.fts p)) (fctx g (ownerTops w.vals p) (PairedVerify.digits PairedVerify.books g 0)) (g.pos.uLog+3)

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
theorem offered_memo (g : PairedVerify.Item) {up : VT × VT}
    (hu : P (here g.pos 0) = some up) :
    offered oracle seed g (sibling g.pos 0 up) =
      (P (.fts (posFin g.pos))).map (onPair w g) := by
  let f := wotsLeafAt 0 g.pos
  let p := posFin g.pos
  let t := STree.fts p
  let a := w.searchHash t
  let h := unshift oracle (parentCarry w.vals w.sr f) f
  let tops := ownerTops w.vals p
  let A := PairedVerify.choose0 0
  let k := g.pos.uLog+3
  let c := fctx g tops (PairedVerify.digits PairedVerify.books g 0)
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

theorem selected_complete {p : VT × VT} (g : PairedVerify.Item)
    (hp : P (.fts (posFin g.pos)) = some p) : Complete (g.pos.uLog+3) p := by
  let f := wotsLeafAt 0 g.pos
  have he : pairU (skipOK f.l.val) w.vals (stream (w.sr f.sub)) f = some p := by
    rw [← pairA_some (sub_up f),show f.sub = _ from sub_zero g.pos]; exact hp
  have fit := fits_unsent he
  rw [show f.sub = _ from sub_zero g.pos,STree.shape,show (posFin g.pos).val = g.pos.nat from rfl,posULog_nat] at fit
  exact fts_complete (by unfold HTPos.uLog; omega) fit

theorem complete_open {p : VT × VT} (g : PairedVerify.Item) (hp : P (.fts (posFin g.pos)) = some p) :
    Complete (g.pos.uLog+3) (onPair w g p) :=
  ⟨Save.full_update _ _ _ _ _ (selected_complete g hp).1,
   Save.full_update _ _ _ _ _ (selected_complete g hp).2⟩

theorem sel_at {p : VT × VT} (g : PairedVerify.Item) (hp : P (.fts (posFin g.pos)) = some p) (k i : Nat) :
    w.selected (.fts (posFin g.pos)) k i = subAt (g.pos.uLog+3) p k i := by
  unfold selected at hp
  rw [Plant.selected,chosenA,hp,STree.height,show (posFin g.pos).val = g.pos.nat from rfl,posULog_nat]; rfl

theorem upper_at {p : VT × VT} (g : PairedVerify.Item) (hp : P (.fts (posFin g.pos)) = some p)
    (k i : Nat) (hk : k < g.pos.uLog) (hi : i < 2^(g.pos.uLog-k)) :
    valAt (g.pos.uLog+3) (onPair w g p) (k+3) i =
      ((w.selected (.fts (posFin g.pos)) (k+3) i).map VT.val).getD 0 := by
  rw [sel_at g hp, valAt, onPair]
  rw [Save.sub_update _ _ _ (g.pos.uLog-1-k) _ _ (by omega) (by rwa [Nat.add_sub_add_right])]
  cases subAt (g.pos.uLog+3) p (k+3) i <;> simp only [Option.map_none,Option.map_some,Save.val]

theorem tops_at {p : VT × VT} (g : PairedVerify.Item) (hp : P (.fts (posFin g.pos)) = some p) :
    let t := STree.fts (posFin g.pos)
    let nd := fun i => ((w.selected t (g.pos.uLog-1+3) i).map VT.val).getD 0
    nodesOf (onPair w g p) = (nd 0,nd 1) := by
  have hu : 0 < g.pos.uLog := by unfold HTPos.uLog; omega
  have ht : g.pos.uLog-1+3+1 = g.pos.uLog+3 := by omega
  dsimp only
  rw [sel_at g hp,sel_at g hp,sub_top _ ht,sub_top _ ht]
  cases p
  simp only [nodesOf,onPair,Save.pair,Prod.map_apply,Save.val]
  rfl

theorem low_inputs (v : CircuitVals) (pos : PosN) {i : Nat} (hi : i < 8 * posU pos.val)
    (x mid : Node) (n : Nat) :
    madeOf v (.fts pos) 0 i (.low x n mid) = some (n, (ownerTops v pos).getD i 0) := by
  rw [madeOf, STree.inputs, dif_pos ⟨rfl,hi⟩,ownerTops,List.getD_eq_getElem _ _ (by simpa using hi),
    List.getElem_map,List.getElem_finRange]; rfl

theorem nonce_at {p : VT × VT} (g : PairedVerify.Item) (hp : P (.fts (posFin g.pos)) = some p)
    (i : Nat) (hi : i < 8 * posU (posFin g.pos).val) :
    nonAt (g.pos.uLog+3) (onPair w g p) 0 i =
      ((w.input (.fts (posFin g.pos)) 0 i).map Prod.fst).getD 0 := by
  obtain ⟨x,n,m,e⟩ := (selected_complete g hp).low (by omega) i
  have h : i < 2^(g.pos.uLog+3-0) := by
    rw [posU_nat] at hi
    rw [Nat.sub_zero,pow_add,Nat.mul_comm]; exact hi
  rw [Plant.input,sel_at g hp, e, Option.bind_some,low_inputs _ _ hi,nonAt,onPair]
  rw [Save.sub_update _ _ _ (g.pos.uLog+2) _ _ (by omega) h,e]; rfl

theorem saved_eighth (h : Hash) (g : PairedVerify.Item) (tops : List (Node × Node)) (o i n : Nat)
    (hi : i < 8) :
    Save.mid h (fctx g tops (PairedVerify.digits PairedVerify.books g 0)) 0 (8*o+i) n
      ((fctx g tops (PairedVerify.digits PairedVerify.books g 0)).lv 0 (8*o+i)) =
    evalWithAnswerFn h (ftsChainM (posFin g.pos).val 0 o 2 i 0 (cap 0 2 - (PairedVerify.digits PairedVerify.books g 0).getD 2 0)
      (chainNodeOf (h ((STree.fts (posFin g.pos)).ask 0 (8*o+i) n
        (tops.getD (8*o+i) 0).1 (tops.getD (8*o+i) 0).2)))) := by
  generalize he : tops.getD (8*o+i) 0 = z
  have E : (fctx g tops (PairedVerify.digits PairedVerify.books g 0)).lv 0 (8*o+i) = z := he
  rw [E]
  change (evalWithAnswerFn h (ftsChainSaveM 16 g.pos.nat 0 ((8*o+i)/8) 2 ((8*o+i)%8)
    ((PairedVerify.digits PairedVerify.books g 0).getD 2 0) _)).2 = _
  rw [ftsChainSaveM,evalWithAnswerFn_bind,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
  dsimp only
  rw [show (8*o+i)/8 = o by omega, show (8*o+i)%8 = i by omega]
  rfl


theorem guard_read {w : Plant} {p : PosN} {o d i n k j : Nat} {ab : Node × Node} (st : Nat)
    (ek : 2-d = k) (ej : 2^(d+1)*o+i = j) (h : w.input (.fts p) k j = some (n,ab)) :
    (w.guardAt p o d i st).getD 0 = evalWithAnswerFn (w.searchHash (.fts p))
      (ftsChainM p.val 0 o d i 0 st (chainNodeOf (w.searchHash (.fts p)
        ((STree.fts p).ask k j n ab.1 ab.2)))) := by
  rw [Plant.guardAt,Plant.start,ek,ej,h]
  rfl

theorem idx_lt {o U i : Nat} (ho : o < U) (hi : i < 8) : 8*o+i < 8*U := by omega

theorem eighth_at {p : VT × VT} (g : PairedVerify.Item) (hp : P (.fts (posFin g.pos)) = some p)
    (o i : Nat) (ho : o < posU (posFin g.pos).val) (hi : i < 8) :
    midAt (g.pos.uLog+3) (onPair w g p) 0 (8*o+i) =
    (w.guardAt (posFin g.pos) o 2 i (cap 0 2 - (PairedVerify.digits PairedVerify.books g 0).getD 2 0)).getD 0 := by
  obtain ⟨x,n,m,e⟩ := (selected_complete g hp).low (by omega) (8*o+i)
  have hl := idx_lt ho hi
  have h : 8*o+i < 2^(g.pos.uLog+3-0) := by
    rw [posU_nat] at hl
    rw [Nat.sub_zero,pow_add,Nat.mul_comm (2^g.pos.uLog)]; exact hl
  have hlw : w.input (.fts (posFin g.pos)) 0 (8*o+i) =
      some (n,(ownerTops w.vals (posFin g.pos)).getD (8*o+i) 0) := by
    rw [Plant.input,sel_at g hp,e,Option.bind_some,low_inputs _ _ hl]
  rw [guard_read (o := o) (i := i) (d := 2) _ rfl rfl hlw,midAt,onPair,Save.sub_update _ _ _ (g.pos.uLog+2) _ _ (by omega) h,e]
  simp only [Option.map_some,Option.getD_some,Save.update,VT.mid]
  exact saved_eighth (w.searchHash (.fts (posFin g.pos))) g (ownerTops w.vals (posFin g.pos)) o i n hi

theorem quarter_at {p : VT × VT} (g : PairedVerify.Item) (hp : P (.fts (posFin g.pos)) = some p)
    (o i : Nat) (ho : o < posU (posFin g.pos).val) (hi : i < 4) :
    midAt (g.pos.uLog+3) (onPair w g p) 1 (4*o+i) =
    (w.guardAt (posFin g.pos) o 1 i (cap 0 1 - (PairedVerify.digits PairedVerify.books g 0).getD 1 0)).getD 0 := by
  obtain ⟨x,l,r,m,e⟩ := (selected_complete g hp).up (k := 1) (by omega) (by omega) (4*o+i)
  have h : 4*o+i < 2^(g.pos.uLog+3-1) := by
    rw [posU_nat,HTPos.U] at ho
    rw [show g.pos.uLog+3-1 = g.pos.uLog+2 by omega,pow_add]; omega
  rw [Plant.guardAt,Plant.start,Plant.input,show 2^(1+1)*o+i = 4*o+i from rfl,
    show 2-1 = 1 from rfl,sel_at g hp,e,Option.bind_some,madeOf,
    midAt,onPair,Save.sub_update _ _ _ (g.pos.uLog+1) _ _ (by omega) h,e]
  simp only [Option.map_some,Option.getD_some,Save.update,VT.mid,Save.mid,fctx,upCtx,
    ftsCtx,STree.ask,
    show (4*o+i)/4 = o by omega, show (4*o+i)%4 = i by omega,
    ftsChainSaveM,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
  rfl

theorem half_at {p : VT × VT} (g : PairedVerify.Item) (hp : P (.fts (posFin g.pos)) = some p)
    (o i : Nat) (ho : o < posU (posFin g.pos).val) (hi : i < 2) :
    midAt (g.pos.uLog+3) (onPair w g p) 2 (2*o+i) =
    (w.guardAt (posFin g.pos) o 0 i (cap 0 0 - (PairedVerify.digits PairedVerify.books g 0).getD 0 0)).getD 0 := by
  obtain ⟨x,l,r,m,e⟩ := (selected_complete g hp).up (k := 2) (by omega) (by omega) (2*o+i)
  have h : 2*o+i < 2^(g.pos.uLog+3-2) := by
    rw [posU_nat,HTPos.U] at ho
    rw [show g.pos.uLog+3-2 = g.pos.uLog+1 by omega,pow_succ]; omega
  rw [Plant.guardAt,Plant.start,Plant.input,show 2^(0+1)*o+i = 2*o+i from rfl,
    show 2-0 = 2 from rfl,sel_at g hp,e,Option.bind_some,madeOf,
    midAt,onPair,Save.sub_update _ _ _ g.pos.uLog _ _ (by omega) h,e]
  simp only [Option.map_some,Option.getD_some,Save.update,VT.mid,Save.mid,fctx,upCtx,
    ftsCtx,STree.ask,
    show (2*o+i)/2 = o by omega, show (2*o+i)%2 = i by omega,
    ftsChainSaveM,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
  rfl

theorem guard_edge (w : Plant) (g : PairedVerify.Item) (d k : Nat) (hd : d < 3)
    (hk : 2^(roundL 0 - 1 - d) = k) :
    edgeOut w g 0 d = (w.guardAt (posFin g.pos) (g.owner 0) d (g.ch.leaf 0 / k ^^^ 1)
      (cap 0 d - (PairedVerify.digits PairedVerify.books g 0).getD d 0)).getD 0 := by
  rw [edgeOut,if_pos ⟨rfl,hd⟩,hk,CodeW.View.digits_match] <;> rfl

theorem saved_path {u : Nat} {p : VT × VT} (hc : Complete (u+3) p) (hu : 0 < u)
    (o x : Nat) (hf : x < 16) :
    let s := saved p (route (u+3) (8*o+x/2))
    [s.getD 2 0,s.getD 1 0,s.getD 0 0] = [midAt (u+3) p 2 (2*o+(x/8 ^^^ 1)),midAt (u+3) p 1 (4*o+(x/4 ^^^ 1)),midAt (u+3) p 0 (8*o+(x/2 ^^^ 1))] := by
  have h1 : (8*o+x/2 ^^^ 1) = 8*o+(x/2 ^^^ 1) := by rw [xor_one,xor_one]; split_ifs <;> omega
  have h2 : ((8*o+x/2)/2 ^^^ 1) = 4*o+(x/4 ^^^ 1) := by rw [xor_one,xor_one]; split_ifs <;> omega
  have h3 : (((8*o+x/2)/2)/2 ^^^ 1) = 2*o+(x/8 ^^^ 1) := by rw [xor_one,xor_one]; split_ifs <;> omega
  have s := hc.save_step (k := 0) (by omega) (8*o+x/2)
  rw [hc.save_step (k := 1) (by omega),hc.save_step (k := 2) (by omega),h1,h2,h3,Nat.sub_zero] at s
  dsimp only
  rw [s]
  rfl

theorem owner_zero (g : PairedVerify.Item) : g.owner 0 < posU (posFin g.pos).val := by
  rw [posU_nat]
  exact S2769.owner_lt_nOwners (Corr.U_pos _) g.ch 0 (by decide)

theorem choice_zero (g : PairedVerify.Item) : g.ch.leaf 0 < 16 :=
  choice_leaf_lt g.ch (r := 0) (by decide)

theorem saved_at {p : VT × VT} (g : PairedVerify.Item) (hp : P (.fts (posFin g.pos)) = some p) :
    let s := saved (onPair w g p) (route (g.pos.uLog+3) (8*g.owner 0 + g.ch.leaf 0 / 2))
    [s.getD 2 0,s.getD 1 0,s.getD 0 0] = [edgeOut w g 0 0,edgeOut w g 0 1,edgeOut w g 0 2] := by
  have hk : g.ch.leaf 0 / 2 ^^^ 1 < 8 := S2795.Red.xor_one_lt (n := 4) (Nat.div_lt_of_lt_mul (choice_zero g))
  have hi : g.ch.leaf 0 / 4 ^^^ 1 < 4 := S2795.Red.xor_one_lt (n := 2) (Nat.div_lt_of_lt_mul (choice_zero g))
  have hj : g.ch.leaf 0 / 8 ^^^ 1 < 2 := S2795.Red.xor_one_lt (n := 1) (Nat.div_lt_of_lt_mul (choice_zero g))
  dsimp only
  rw [saved_path (complete_open g hp) (by unfold HTPos.uLog; omega) _ _ (choice_zero g),
    eighth_at g hp _ _ (owner_zero g) hk,quarter_at g hp _ _ (owner_zero g) hi,half_at g hp _ _ (owner_zero g) hj,
    guard_edge w g 0 8 (by decide) (by decide),guard_edge w g 1 4 (by decide) (by decide),
    guard_edge w g 2 2 (by decide) (by decide)]

theorem edge_list (w : Plant) (g : PairedVerify.Item) :
    [edgeOut w g 0 0,edgeOut w g 0 1,edgeOut w g 0 2] ++ staticRows w.vals g 15 =
      (List.range 15).flatMap fun r => (List.range (roundL r)).map (edgeOut w g r) := by
  unfold staticRows
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons, ← List.append_assoc]
  refine congrArg₂ List.append ?_ ?_
  · have split4 (f a : Nat → Node) (h3 : a 3 = f 3) :
        [f 0,f 1,f 2] ++ ((List.range (roundL 0)).drop (if (0:Nat) = 0 then 3 else 0)).map a =
          (List.range (roundL 0)).map f := by
      change [f 0,f 1,f 2,a 3] = [f 0,f 1,f 2,f 3]
      rw [h3]
    apply split4; symm; rw [edgeOut,if_neg (by decide)]
  · rw [List.flatMap_map,List.flatMap_map,List.flatMap_def,List.flatMap_def]
    refine congrArg List.flatten (List.map_congr_left fun r _ => ?_)
    simp only [Nat.succ_ne_zero,if_false,List.drop_zero]
    exact List.map_congr_left fun d _ => (if_neg (fun e => Nat.succ_ne_zero _ e.1) : edgeOut w g r.succ d = _).symm

theorem open_eq (g : PairedVerify.Item) (p : VT × VT) (guard : Node) (es : List Node) :
    let bs := route g.pos.uLog (g.owner 0) ++ route 3 (g.ch.leaf 0 / 2)
    let s := saved p bs
    openFts (PairedVerify.old g) p guard es = ⟨nodesOf p,guard,[s.getD 2 0,s.getD 1 0,s.getD 0 0] ++ es,
      (openPair p bs).1.drop 3,(openPair p bs).2⟩ := by
  dsimp only [openFts,PairedVerify.old,GoodDigest.owner,PairedVerify.Item.owner]
  generalize route g.pos.uLog (CodeW.owner g.pos.U g.ch 0) ++ route 3 (g.ch.leaf 0 / 2) = bs
  cases bs <;> rfl

theorem fts_open {p : VT × VT} (g : PairedVerify.Item) (hp : P (.fts (posFin g.pos)) = some p) :
    openFts (PairedVerify.old g) (onPair w g p) (sentGuard w.vals g) (staticRows w.vals g 15) = ftsOut w g := by
  let o := g.owner 0
  let q := g.ch.leaf 0 / 2
  let H := g.pos.uLog + 3
  have ho : o < posU (posFin g.pos).val := owner_zero g
  have hq : q < 8 := Nat.div_lt_of_lt_mul (choice_zero g)
  have hc := complete_open g hp
  have path := hc.upper o q hq
  have hv : ∀ j ∈ List.range g.pos.uLog, valAt H (onPair w g p) (j+3) (o/2^j ^^^ 1) =
      ((w.selected (.fts (posFin g.pos)) (j+3) (o/2^j ^^^ 1)).map VT.val).getD 0 := by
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
  have ep : (openPair (onPair w g p) (route H (8*o+q))).2 =
      ((w.input (.fts (posFin g.pos)) 0 (8*o+q)).map Prod.fst).getD 0 :=
    (congrArg Prod.snd (hc.path o q hq)).trans (nonce_at g hp _ (idx_lt ho hq))
  have ha := path.trans (List.map_congr_left hv)
  rw [open_eq,eighth_route _ _ _ hq]
  rw [hs,edge_list,tops_at g hp,ha,ep]
  rw [ftsOut,sentGuard]
  rfl

end ShrincsGolfCandidate.S2769.Red.SignU
