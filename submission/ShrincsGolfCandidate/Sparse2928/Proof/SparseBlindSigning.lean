import ShrincsGolfCandidate.Sparse2928.Proof.SparseIssuedRole
import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperSignedRows
namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SparseBlindGame V3.SecCodec PublicVerify PublicSign
open _root_.Sparse2928.Digits
set_option maxHeartbeats 340000
set_option maxRecDepth 6900

noncomputable def rawWordSearch {D : Type} (q : Nat→Query) (l : Fin 4) (fuel start : Nat) :
    OracleComp (V3.BlindCore.Blind D) (Option (Nat × (Fin (htL l)→Nat))) :=
  simulateQ (fun v=>raw v) (search q (readDigits l) fuel start)

private theorem fixed_raw_transform {D α : Type} [DecidableEq D] (g : V3.BlindCore.Table D)
    (base : Hash) (r : V3.BlindCore.Record D) (bad : Bool) (p : M α) :
    (simulateQ (V3.BlindCore.fixedMonitor g base) (simulateQ (fun v=>raw v) p)).run (r,bad)=
      pure (run base p,r,bad) := by
  induction p using OracleComp.inductionOn with
  | pure v=>rfl
  | query_bind q k ih=>
    simp only [simulateQ_bind,simulateQ_spec_query,raw,V3.BlindCore.fixedMonitor,StateT.run_bind,
      StateT.run,pure_bind,run,evalWithAnswerFn_bind,evalWithAnswerFn_query]
    exact ih _

theorem plant_off (key : Node) (w : V3.SecPlanting.Words Site) (base : Hash) (q : Query)
    (off0 : _root_.Sparse2928.tag q≠0) (off1 : _root_.Sparse2928.tag q≠1) :
    @Eq (BitVec 256) (plantRef key w base q) (base q) := by
  have no:choosePlant key q=none := by
    cases eq:choosePlant key q with
    | none=>rfl
    | some row=>
      obtain ⟨query,_⟩:=choose_spec key q row eq
      subst q
      cases row with
      | gate a=>exact (off0 a.actual_zero_tag).elim
      | seed l t i j=>
        have tag:=fields_seed key 0 l i j t (by decide) (by omega) i.isLt j.isLt
        exact (off1 ((tag_fields _).trans (congrArg Fields.tag tag))).elim
  simp only [plantRef,V3.SecBlindGame.reference,plantDecode,no,Option.map_none]

theorem grinding_same {α : Type} (a b : Hash) (q : Nat→Query) (read : BitVec 256→Option α)
    (eq : ∀c,@Eq (BitVec 256) (a (q c)) (b (q c))) (fuel start : Nat) :
    run a (search q read fuel start)=run b (search q read fuel start) := by
  induction fuel generalizing start with
  | zero=>rfl
  | succ n ih=>
    simp only [run,search,evalWithAnswerFn_bind,eval_queryH,eq]
    cases selected:read (b (q start)) with
    | none=>exact ih _
    | some x=>rfl

private theorem grows (hist : List Issued) (r : Issued) (s : Site) : Visible hist s→Visible (r::hist) s := by
  cases s with
  | seed | link=>
    rintro ⟨j,k,x,mem,rest⟩
    exact ⟨j,k,x,List.mem_cons_of_mem _ mem,rest⟩
  | leaf | branch=>
    rintro (top|⟨x,mem,rest⟩)
    · exact Or.inl top
    · exact Or.inr ⟨x,List.mem_cons_of_mem _ mem,rest⟩

def growAcc (a : Acc) (l : Fin 4) (c : Nat) (tree : Node129 × List Node129) : Acc :=
  ⟨tree.1,a.nodes++tree.2,Function.update a.counters l c⟩

private def leafSlot (pos : Position) (l : Fin 4) : Fin 4096 :=
  ⟨rowLeaf pos l,(Nat.mod_lt _ (by positivity)).trans_le (stepBound l).2.2⟩

noncomputable def openRow (hist : List Issued) (pos : Position) (l : Fin 4)
    (a : Acc) (record : V3.BlindCore.Record Site) :
    OracleComp (V3.BlindCore.Blind Site) (Option Acc × List Issued × V3.BlindCore.Record Site) := do
  let some (c,d)←rawWordSearch (signQuery pos l a) l (_root_.Sparse2928.trialCount (some l)) 0
    | return (none,hist,record)
  let newHist:=rowIssue l (rowTree pos l) (rowLeaf pos l) d :: hist
  let seen←discloseAll (scopeSites (Visible newHist)) record
  let tree:=recordTree seen l (rowTree pos l) (leafSlot pos l) d
  return (some (growAcc a l c tree),newHist,seen)

theorem upper_fun (h : Hash) (sk : SecretKey) (pos : Position) (l : Fin 4) (a : Acc) :
    run h (upperSign sk pos l a)=
      (run h (search (signQuery pos l a) (readDigits l) (_root_.Sparse2928.trialCount (some l)) 0)).map
        (fun v=>growAcc a l v.1 (run h (htTree sk l (rowLeaf pos l) (rowTree pos l) v.2))) := by
  simp only [run,upperSign,evalWithAnswerFn_bind]
  dsimp only [signQuery,rowLeaf,rowTree,rowIx,_root_.Sparse2928.layerIndex]
  cases choice:evalWithAnswerFn h (search (fun c=>_root_.Sparse2928.wordQ l (pos.val/2^(_root_.Sparse2928.layerShift l)%2^htH l) c
    (BitVec.ofNat 64 (pos.val/2^(_root_.Sparse2928.layerShift l)/2^htH l)) (flatten a.current))
    (readDigits l) (_root_.Sparse2928.trialCount (some l)) 0) with
  | none=>
    have named : evalWithAnswerFn h (search (signQuery pos l a) (readDigits l) (_root_.Sparse2928.trialCount (some l)) 0)=none:=choice
    rw [named];rfl
  | some pair=>
    have named : evalWithAnswerFn h (search (signQuery pos l a) (readDigits l) (_root_.Sparse2928.trialCount (some l)) 0)=some pair:=choice
    rw [named]
    rcases pair with ⟨c,d⟩
    simp only [evalWithAnswerFn_bind,evalWithAnswerFn_pure,Option.map_some];rfl

def nextRows (hist : List Issued) (pos : Position) (l : Fin 4) :
    Option (Nat × (Fin (htL l)→Nat))→List Issued
  | none=>hist
  | some (_,d)=>rowIssue l (rowTree pos l) (rowLeaf pos l) d::hist

private theorem snapshot_value (g : V3.BlindCore.Table Site) (hist : List Issued) (s : Site)
    (live : Visible hist s) : snapshot g hist s=some (g s) := by classical simp [snapshot,live]

theorem openRow_residual (w : V3.SecPlanting.Words Site) (base rawBase : Hash) (agree4 : ∀q,_root_.Sparse2928.tag q=4 → @Eq (BitVec 256) (base q) (rawBase q)) (sk : SecretKey)
    (hist : List Issued) (pos : Position) (l : Fin 4) (a : Acc) (bad : Bool) :
    let g:=lowTable w
    let h:=plantRef (Frames.seed sk) w base
    let initial:=snapshot g hist
    let trials:=run h (search (signQuery pos l a) (readDigits l) (_root_.Sparse2928.trialCount (some l)) 0)
    let hist':=nextRows hist pos l trials
    let record:=snapshot g hist'
    (simulateQ (V3.BlindCore.fixedMonitor g rawBase) (openRow hist pos l a initial)).run (initial,bad)=
      pure ((run h (upperSign sk pos l a),hist',record),record,bad) := by
  intro g h initial trials hist' record
  have fixed:=fixed_raw_transform g rawBase initial bad
    (search (signQuery pos l a) (readDigits l) (_root_.Sparse2928.trialCount (some l)) 0)
  have eq (i : Nat) : @Eq (BitVec 256) (h (signQuery pos l a i)) (rawBase (signQuery pos l a i)) := by
    have domain:=(_root_.Sparse2928.word_domain l (rowLeaf pos l) i (rowTree pos l) (flatten a.current)).1
    have tag : _root_.Sparse2928.tag (signQuery pos l a i)=4:=domain
    exact (plant_off _ _ _ _ (by omega) (by omega)).trans (agree4 _ tag)
  have agree:=grinding_same h rawBase (signQuery pos l a) (readDigits l) eq (_root_.Sparse2928.trialCount (some l)) 0
  change _=pure (run rawBase _,initial,bad) at fixed
  rw [←agree] at fixed
  change (simulateQ (V3.BlindCore.fixedMonitor g rawBase) (rawWordSearch (signQuery pos l a) l (_root_.Sparse2928.trialCount (some l)) 0)).run (initial,bad)=pure (trials,initial,bad) at fixed
  simp only [openRow,simulateQ_bind,StateT.run_bind,fixed,pure_bind]
  change _=pure ((run h (upperSign sk pos l a),nextRows hist pos l trials,snapshot g (nextRows hist pos l trials)),
    snapshot g (nextRows hist pos l trials),bad)
  rw [upper_fun]
  change _=pure ((trials.map _,nextRows hist pos l trials,snapshot g (nextRows hist pos l trials)),
    snapshot g (nextRows hist pos l trials),bad)
  cases result:trials with
  | none=>rfl
  | some pair=>
    obtain ⟨c,d⟩:=pair
    let r:=rowIssue l (rowTree pos l) (rowLeaf pos l) d
    let sites:=scopeSites (Visible (r::hist))
    let updated:=snapshot g (r::hist)
    have fill : filled g initial sites=updated:=scope_update g (Visible hist) (Visible (r::hist)) (grows hist r)
    have disclose:=discloseAll_fixed g rawBase sites initial bad
    rw [fill] at disclose
    have tree:=issued_role w base sk hist l (rowTree pos l) (leafSlot pos l)
      (Nat.mod_lt _ (by positivity)) d updated (snapshot_value g (r::hist))
    change ((simulateQ (V3.BlindCore.fixedMonitor g rawBase) (discloseAll sites initial >>= _)).run (initial,bad))=
      pure ((some (growAcc a l c (run h (htTree sk l (rowLeaf pos l) (rowTree pos l) d))),r::hist,updated),updated,bad)
    simp only [simulateQ_bind,StateT.run_bind,disclose,pure_bind,simulateQ_pure,StateT.run_pure,tree]
    rfl

theorem openRow_fixed (w : V3.SecPlanting.Words Site) (base : Hash) (sk : SecretKey)
    (hist : List Issued) (pos : Position) (l : Fin 4) (a : Acc) (bad : Bool) :
    let g:=lowTable w
    let h:=plantRef (Frames.seed sk) w base
    let initial:=snapshot g hist
    let trials:=run h (search (signQuery pos l a) (readDigits l) (_root_.Sparse2928.trialCount (some l)) 0)
    let hist':=nextRows hist pos l trials
    let record:=snapshot g hist'
    (simulateQ (V3.BlindCore.fixedMonitor g base) (openRow hist pos l a initial)).run (initial,bad)=
      pure ((run h (upperSign sk pos l a),hist',record),record,bad) :=
  openRow_residual w base base (fun _ _=>rfl) sk hist pos l a bad


end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.openRow_fixed
