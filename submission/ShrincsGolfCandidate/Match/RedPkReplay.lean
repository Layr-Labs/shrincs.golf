-- Modified 2026-12-18 by Kasimir for paired history and actual rank decisions.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.RedPkPoints
set_option debug.skipKernelTC true

/-!
# Replay of the physical root, half and quarter exchanges

The two worlds agree on the exposed table. At a changed coordinate the
view fixes the guard functions and the collision pattern needed to rename
each path. Use those permutations to transport the search, including retries,
first reads and failed searches. At every disclosed coordinate the renaming
is the identity. The openings below exclude the two hidden products and
the shared wires, which are handled separately by `Deal.concord`.
-/

namespace ShrincsGolfCandidate.S2769.Red.Gate38.Joint.Deal.Rename
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Signer
open PkF (All FShape fshape Tip)
open PkF.Menu (ctx below_ctx Box)
open S2795.Red (asked asked_bind asked_pure asked_hQuery decodeBy_spec decodeBy_none)
open S2795.Scheme (evalWithAnswerFn_hQuery hQuery)
open S2795.Wire (queryTag wireBgsGuard)
open ShrincsGolfCandidate.Match (disc mem_disc)
open Realization (Bounds Base)
open PkF.Transport (Map fold_run fold_first)
open Classical
noncomputable section
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

/-! ## Recover the physical search from the lower table and the order of first reads. -/

section
/-- The extension of a lower table uses the residual stream for the
remaining addresses. Its key order must agree with the resulting run. -/
def desk (v : CircuitVals) (p : PosN) (f : Stream) (z : Bank) (ks : List Query) : Hash :=
  fun q => ((pick (wires v p) q).map (extract p z)).getD
    (Memo.oracle (fixedLeaf v) (stream f) ks q)

variable {adv : Adversary Sizes69} {Q : ℕ} {b : Bounds adv Q} {hb : wide b}

def logOf (w : Plant) (p : PosN) := callsOf w.vals (w.sr (.fts p)) (.fts p)

structure Given (w : Plant) (p : PosN) (v : CircuitVals) (f : Stream) (z : Bank) : Prop where
  vals : w.vals = v
  entry : ∀ i q, (logOf w p)[i]? = some q →
    stream (w.sr (.fts p)) i = ((pick (wires v p) q).map (extract p z)).getD (stream f i)

theorem given (hb : wide b) (x : Pool (Base b)) (p : PosN) :
    Given (play hb x).w p (play hb x).w.vals (x.1.1.sr (.fts p)) (fun k => x.2 (p,k)) := by
  refine ⟨rfl,?_⟩
  let a := pad hb (exchange hb x)
  let w := a.1.1
  let t := bundle w.sr a.2 p
  have he : part p (bundle (fromStreams b a).1.1.sr (fromStreams b a).2 p) =
      placed (wires w.vals p) w.vals (.fts p) (part p t) := part_insert t _
  rw [show fromStreams b a = x from pool_id hb x] at he
  intro i q h
  have r := at_key (wires w.vals p) w.vals (.fts p) (part p t) (n:=i) (q:=q) h
  rw [← he] at r
  exact r

section
variable {w : Plant} {v : CircuitVals} {p : PosN} {f : Stream} {z : Bank}

theorem desk_low (v : CircuitVals) (p : PosN) (f : Stream) (z : Bank) (ks : List Query)
    (i : Wire p) : desk v p f z ks (wires v p i) = extract p z i := by
  rw [desk,(pick_eq _).mpr rfl]; rfl

theorem desk_stock (v : CircuitVals) (p : PosN) (f : Stream) (z : Bank) (ks : List Query)
    (o : O p) : Stock (desk v p f z ks) v p o.val (z (owner o)) := by
  have e := stock (desk_low v p f z ks) o z
  rwa [replace_extract] at e

theorem desk_fixed (v : CircuitVals) (p : PosN) (f : Stream) (z : Bank) (ks : List Query)
    (q : Query) {a} (he : fixedLeaf v q = some a) : desk v p f z ks q = a := by
  unfold desk
  cases e : pick (wires v p) q with
  | none => simp [Memo.oracle,Memo.answer,he]
  | some i =>
    rw [← (pick_eq _).mp e,fixed] at he
    cases he

theorem Given.read (h : Given w p v f z) {q : Query} (hm : q ∈ logOf w p) :
    desk v p f z (logOf w p) q = stream (w.sr (.fts p)) ((logOf w p).idxOf q) := by
  have hf : fixedLeaf v q = none := h.vals ▸ Memo.callsOf_fresh hm
  rw [desk,Memo.oracle,Memo.answer,hf,Option.getD_none]
  exact (h.entry _ _ (List.getElem?_idxOf hm)).symm

theorem Given.real (h : Given w p v f z) :
    PkF.Menu.Reproduces w p (desk v p f z (logOf w p)) := by
  obtain rfl := h.vals
  apply Memo.callsOf_replay
  · intro q _ a e; exact desk_fixed _ _ _ _ _ q e
  · intro i q e
    obtain ⟨hm,hi⟩ := index _ (Memo.callsOf_once ..) e
    have hh := h.read hm
    rw [show (logOf w p).idxOf q = i from hi] at hh
    exact hh

/-- Two proposed runs on one physical table need only agree on
coincident first reads. This determines all repeated reads as well. -/
theorem reconcile {α : Type} (C : Memo.Fixed) (s : ℕ → Raw) (g : Hash)
    (m : OracleComp HashSpec α) :
    ∀ ks, (∀ q a, C q = some a → g q = a) →
    (∀ i q, (Memo.run C s m ks).keys[i]? = some q →
      ((asked g m).foldl (Memo.insert C) ks)[i]? = some q → g q = s i) →
    (Memo.run C s m ks).out = evalWithAnswerFn g m ∧
    (Memo.run C s m ks).keys = (asked g m).foldl (Memo.insert C) ks := by
  induction m using OracleComp.inductionOn with
  | pure => exact fun _ _ _ => ⟨rfl,rfl⟩
  | query_bind q k ih =>
    intro ks hf he
    have hq : Memo.answer C s ks q = g q := by
      unfold Memo.answer
      cases h : C q with
      | some a => exact (hf _ _ h).symm
      | none =>
        apply Eq.symm
        apply he _ q
        · rw [← fold_run]; exact fold_first C _ _ _ h
        · exact fold_first C _ _ _ h
    erw [Memo.query] at he ⊢
    dsimp only at he ⊢
    rw [hq] at he ⊢
    exact ih (g q) _ hf he

theorem Given.identify (h : Given w p v f z) (ks : List Query) (hd : ks.Nodup)
    (he : (asked (desk v p f z ks) (treeProg v (.fts p))).foldl (Memo.insert (fixedLeaf v)) [] = ks) :
    pairA w.vals (w.sr (.fts p)) (.fts p) = evalWithAnswerFn (desk v p f z ks) (treeProg v (.fts p)) ∧
    logOf w p = ks := by
  obtain rfl := h.vals
  have H := reconcile (fixedLeaf w.vals) (stream (w.sr (.fts p))) (desk w.vals p f z ks)
    (treeProg w.vals (.fts p)) [] (fun q _ e => desk_fixed _ _ _ _ _ q e)
  rw [he] at H
  refine H fun i q hi hq => ?_
  have hm : q ∈ logOf w p := (index _ (Memo.callsOf_once ..) hi).1
  have hn := Memo.callsOf_fresh hm
  rw [desk,Memo.oracle,Memo.answer,hn,Option.getD_none,(index ks hd hq).2,h.entry _ _ hi]
end

end

variable {v : CircuitVals} {p : PosN} {q : Query} {h g : Hash} {f : Stream} {z z' : Bank}
  {sd : List PairedVerify.Item} {u u' : Query → Prop}
local notation "T" => STree.fts p
local notation "C" => ctx v p
local notation "K0" => (posULog p.val + 3)

/-! ## Match paths step by step and extend the finite correspondence to a permutation. -/

section
def ans (h : Hash) (q : Query) : Raw := h q

/-- Compare the two paths at every step, preserving merged prefixes.
If their final entries are injective then so are all earlier entries. -/
def path (h : Hash) (p : PosN) (k i : ℕ) (q : Query) (s : ℕ) : Node :=
  let d := 2-k
  let m := 2^(d+1)
  evalWithAnswerFn h (ftsChainM p.val 0 (i/m) d (i%m) 0 s (chainNodeOf (h q)))

def ticket (h : Hash) (v : CircuitVals) (p : PosN) (k i : ℕ) (n : V) : Query :=
  if k = 0 then (ctx v p).ask 0 i n.1.1.val ((ctx v p).lv 0 i).1 ((ctx v p).lv 0 i).2
  else if k = 1 then (ctx v p).ask 1 i 0 (PkF.Menu.eighth h (ctx v p) (2*i) n.1.1)
    (PkF.Menu.eighth h (ctx v p) (2*i+1) n.1.2)
  else (ctx v p).ask 2 i 0 (PkF.Menu.quarter h (ctx v p) (2*i) n.1)
    (PkF.Menu.quarter h (ctx v p) (2*i+1) n.2)

def trk (h : Hash) (v : CircuitVals) (p : PosN) (k i s : ℕ) (n : V) :=
  path h p k i (ticket h v p k i n) s

def lengthAt (k : ℕ) := cap 0 (2-k)

theorem final_e (h : Hash) (v : CircuitVals) (p : PosN) (i : ℕ) (n : V) :
    trk h v p 0 i (lengthAt 0) n = PkF.Menu.eighth h (ctx v p) i n.1.1 := by
  unfold PkF.Menu.eighth tv tipOut finishAt
  rw [(below_ctx ..).finish]
  change _ = (evalWithAnswerFn h (ftsChainSaveM 16 p.val 0 (i/8) 2 (i%8) 0 _)).1
  rw [PkF.Reset.Place.finish_save]
  unfold trk path lengthAt
  rw [ticket,if_pos rfl]
  norm_num only

theorem final_q (h : Hash) (v : CircuitVals) (p : PosN) (i : ℕ) (n : V) :
    trk h v p 1 i (lengthAt 1) n = PkF.Menu.quarter h (ctx v p) i n.1 := by
  unfold PkF.Menu.quarter jv joinOut finishAt
  rw [(below_ctx ..).finish]
  change _ = (evalWithAnswerFn h (ftsChainSaveM 16 p.val 0 (i/4) 1 (i%4) 0 _)).1
  rw [PkF.Reset.Place.finish_save]
  unfold trk path lengthAt
  rw [ticket,if_neg (by decide : (1:ℕ) ≠ 0),if_pos rfl]
  norm_num only

theorem final_h (h : Hash) (v : CircuitVals) (p : PosN) (i : ℕ) (n : V) :
    trk h v p 2 i (lengthAt 2) n = PkF.Menu.half h (ctx v p) i n := by
  unfold PkF.Menu.half jv joinOut finishAt
  rw [(below_ctx ..).finish]
  change _ = (evalWithAnswerFn h (ftsChainSaveM 16 p.val 0 (i/2) 0 (i%2) 0 _)).1
  rw [PkF.Reset.Place.finish_save]
  unfold trk path lengthAt
  rw [ticket,if_neg (by decide : (2:ℕ) ≠ 0),if_neg (by decide : (2:ℕ) ≠ 1)]
  norm_num only

theorem path_succ (h : Hash) (p : PosN) (k i : ℕ) (q : Query) (s : ℕ) :
    path h p k i q (s+1) = chainNodeOf (h
      (wireBgsGuard p.val 0 (i/2^(2-k+1)) (2-k) (i%2^(2-k+1)) s (path h p k i q s))) := by
  let o := i/2^(2-k+1)
  let d := 2-k
  let j := i%2^(2-k+1)
  let b := fun (t : ℕ) (a : Node) (n : ℕ) => evalWithAnswerFn h (ftsChainM p.val 0 o d j t n a)
  suffices hh : ∀ t a, b t a (s+1) = chainNodeOf (h (wireBgsGuard p.val 0 o d j (t+s) (b t a s))) by
    have e := hh 0 (chainNodeOf (h q))
    rw [Nat.zero_add] at e; exact e
  induction s with
  | zero => intros; rfl
  | succ s ih =>
    intro t a
    unfold b at *
    rw [ftsChainM,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,ih,ftsChainM,
      evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,show t+1+s = t+(s+1) by omega]

theorem path_in (h : Hash) (p : PosN) (k i : ℕ) (q : Query) (s : ℕ) :
    ∃ x : X, path h p k i q s = node x := by
  cases s with
  | zero => exact ⟨red (h q),(node_red _).symm⟩
  | succ s => rw [path_succ]; exact ⟨_,(node_red _).symm⟩

theorem merge {k i s t : ℕ} (ht : s ≤ t) {q r : Query}
    (he : path h p k i q s = path h p k i r s) : path h p k i q t = path h p k i r t := by
  induction t, ht using Nat.le_induction with
  | base => exact he
  | succ _ _ ih => rw [path_succ,path_succ,ih]

def deck (h : Hash) (p : PosN) (k i : ℕ) :=
  deckAt h p.val (i/2^(2-k+1)) (2-k) (i%2^(2-k+1)) 0 (lengthAt k)

theorem along {k i s : ℕ} (hs : s ≤ lengthAt k) (hd : deck h p k i = deck g p k i)
    {q r : Query} (hr : h q = g r) : path h p k i q s = path g p k i r s := by
  induction s with
  | zero => exact congrArg chainNodeOf hr
  | succ s ih =>
    rw [path_succ,path_succ,← ih (by omega)]
    obtain ⟨x,he⟩ := path_in h p k i q s
    rw [he]
    have eq := congrFun (congrFun hd ⟨s,hs⟩) x
    change (h (wireBgsGuard _ _ _ _ _ (0+s) (node x)) : Raw) = g (wireBgsGuard _ _ _ _ _ (0+s) (node x)) at eq
    rw [Nat.zero_add] at eq
    rw [eq]

/-- Dirty sides reveal their starts. A changed side has distinct endpoints
in each run. Each level uses only its own index digits. -/
def Distinct (h : Hash) (v : CircuitVals) (p : PosN) (k i : ℕ) :=
  ∀ n m, trk h v p k i (lengthAt k) n = trk h v p k i (lengthAt k) m →
    ∀ g, ticket g v p k i n = ticket g v p k i m

def EqualStart (h g : Hash) (v : CircuitVals) (p : PosN) (k i : ℕ) :=
  ∀ n, ans h (ticket h v p k i n) = ans g (ticket g v p k i n)

def Hidden (sd : List PairedVerify.Item) (p : PosN) (k i : ℕ) :=
  ¬ CodeW.View.EdgeK (posU p.val) (hist sd p.val) 0 (i/2^(2-k+1)) (2-k) (i%2^(2-k+1)) (lengthAt k)

def Outside (h : Hash) (v : CircuitVals) (p : PosN) (u : Query → Prop) (i : ℕ) :=
  ∀ a b, Box h (ctx v p) ⟨.fts p,3,i,0,a,b⟩ → u ((STree.fts p).ask 3 i 0 a b)

structure Related (h g : Hash) (v : CircuitVals) (p : PosN) (sd : List PairedVerify.Item)
    (u u' : Query → Prop) (k i : ℕ) : Prop where
  guards : deck h p k i = deck g p k i
  seeds : EqualStart h g v p k i ∨
    Distinct h v p k i ∧ Distinct g v p k i ∧ Hidden sd p k i ∧
    (k = 2 → Outside h v p u (i/2) ∧ Outside g v p u' (i/2))

theorem perm_spec {k i s : ℕ} (hs : s ≤ lengthAt k)
    (hr : Related h g v p sd u u' k i) :
    ∃ e : Equiv.Perm Node, (∀ n, e (trk h v p k i s n) = trk g v p k i s n) ∧
      (EqualStart h g v p k i → e = Equiv.refl _) := by
  by_cases h0 : EqualStart h g v p k i
  · exact ⟨Equiv.refl _,fun n => along hs hr.guards (h0 n),fun _ => rfl⟩
  obtain ⟨hx,hy,_⟩ := hr.seeds.resolve_left h0
  have he (n m : V) : trk h v p k i s n = trk h v p k i s m ↔
      trk g v p k i s n = trk g v p k i s m := by
    constructor <;> intro hh
    · rw [trk,trk,hx n m (merge hs hh) g]
    · rw [trk,trk,hy n m (merge hs hh) h]
  let F := trk h v p k i s
  let G := trk g v p k i s
  let r (a : Set.range F) := a.property.choose
  have er (a : Set.range F) : F (r a) = a.val := a.property.choose_spec
  obtain ⟨e,he'⟩ := Equiv.Perm.exists_extending_pair (fun a : Set.range F => a.val)
    (fun a => G (r a)) Subtype.val_injective
    (fun a b hab => Subtype.ext ((er a).symm.trans (((he _ _).mpr hab).trans (er b))))
  refine ⟨e,fun n => ?_,fun h => (h0 h).elim⟩
  let a : Set.range F := ⟨F n,n,rfl⟩
  exact (he' a).trans ((he _ _).mp (er a))

end

/-! ## Relate the raw inputs at each quarter and half to their loaded cells. -/

section
def Small (p : PosN) (k i : ℕ) := k < 3 ∧ i < 2^(posULog p.val+3-k)

def Ready (h g : Hash) (v : CircuitVals) (p : PosN) (sd : List PairedVerify.Item)
    (u u' : Query → Prop) :=
  ∀ k i, Small p k i → Related h g v p sd u u' k i

def QClose (h g : Hash) (v : CircuitVals) (p : PosN) (sd : List PairedVerify.Item)
    (u u' : Query → Prop) (i : ℕ) :=
  Related h g v p sd u u' 1 i ∧ ∀ l : Fin 2, Related h g v p sd u u' 0 (2*i+l.val)

def Close (h g : Hash) (v : CircuitVals) (p : PosN) (sd : List PairedVerify.Item)
    (u u' : Query → Prop) (i : ℕ) :=
  Related h g v p sd u u' 2 i ∧ ∀ l : Fin 2, QClose h g v p sd u u' (2*i+l.val)

theorem coordinates {P : ℕ → ℕ → Prop} (hp : ∀ (o : O p) (b : Fin 2),
    P 2 (2*o.val+b.val) ∧ ∀ l : Fin 2, P 1 (2*(2*o.val+b.val)+l.val) ∧
      ∀ m : Fin 2, P 0 (2*(2*(2*o.val+b.val)+l.val)+m.val)) :
    ∀ k i, Small p k i → P k i := by
  rintro k i ⟨hk,hi⟩
  interval_cases k
  · rw [Nat.sub_zero,pow_add,Nat.mul_comm] at hi
    change i < 8*posU p.val at hi
    have e := ((hp ⟨i/8,by change i/8 < posU p.val; omega⟩ ⟨i/4%2,by omega⟩).2
      ⟨i/2%2,by omega⟩).2 ⟨i%2,by omega⟩
    exact (show 2*(2*(2*(i/8)+i/4%2)+i/2%2)+i%2 = i by omega) ▸
      (show P 0 (2*(2*(2*(i/8)+i/4%2)+i/2%2)+i%2) from e)
  · rw [show K0-1 = posULog p.val+2 by omega,pow_add,Nat.mul_comm] at hi
    change i < 4*posU p.val at hi
    have e := ((hp ⟨i/4,by change i/4 < posU p.val; omega⟩ ⟨i/2%2,by omega⟩).2 ⟨i%2,by omega⟩).1
    exact (show 2*(2*(i/4)+i/2%2)+i%2 = i by omega) ▸
      (show P 1 (2*(2*(i/4)+i/2%2)+i%2) from e)
  · rw [show K0-2 = posULog p.val+1 by omega,pow_succ'] at hi
    change i < 2*posU p.val at hi
    have e := (hp ⟨i/2,by change i/2 < posU p.val; omega⟩ ⟨i%2,by omega⟩).1
    exact (show 2*(i/2)+i%2 = i by omega) ▸ (show P 2 (2*(i/2)+i%2) from e)

theorem loadAt {o : ℕ} {a : Coin} (hx : Stock h v p o a) (b : Fin 2) :
    Loaded h v p (2*o+b.val) (select b a.2) := by
  fin_cases b
  · exact hx.1
  · exact hx.2

theorem q_at {i : ℕ} {a : HalfCoins} (hx : Loaded h v p i a) (l : Fin 2) :
    QuarterLoaded h v p (2*i+l.val) (select l a.2.2) := by
  fin_cases l
  · exact hx.2.2.1
  · exact hx.2.2.2

theorem e_at {i : ℕ} {a : QuarterCoins} (hx : QuarterLoaded h v p i a) (l : Fin 2) :
    select l a.2.2 = eighthAt h v p (2*i+l.val) := by
  rw [hx.2.2]
  fin_cases l <;> rfl

def qRaw (a : QuarterCoins) (n : QuarterIndex) := a.2.1.1 (keys eighth eighth a.2.2 n)
def halfRaw (a : HalfCoins) (n : V) :=
  a.2.1.1 (packPair (quarterEnd a.2.2.1 n.1,quarterEnd a.2.2.2 n.2))

theorem q_raw {i : ℕ} {a : QuarterCoins} (hx : QuarterLoaded h v p i a) (n : V) :
    qRaw a n.1 = ans h (ticket h v p 1 i n) := by
  rw [qRaw,keys_eq h v p i hx,hx.2.1,ticket,if_neg (by decide : (1:ℕ) ≠ 0),if_pos rfl]
  rfl

theorem raw_at {i : ℕ} {a : HalfCoins} (hx : Loaded h v p i a) (n : V) :
    halfRaw a n = ans h (ticket h v p 2 i n) := by
  rw [halfRaw,packPair,quarter_eq h v p _ hx.2.2.1,quarter_eq h v p _ hx.2.2.2,
    hx.2.1,ticket,if_neg (by decide : (2:ℕ) ≠ 0),if_neg (by decide : (2:ℕ) ≠ 1)]
  rfl

theorem q_identical {i : ℕ} {a : QuarterCoins} (hx : QuarterLoaded h v p i a) (hy : QuarterLoaded g v p i a) :
    (deck h p 1 i = deck g p 1 i ∧ EqualStart h g v p 1 i) ∧ ∀ l : Fin 2,
      deck h p 0 (2*i+l.val) = deck g p 0 (2*i+l.val) ∧ EqualStart h g v p 0 (2*i+l.val) := by
  refine ⟨⟨hx.1.symm.trans hy.1,fun n => (q_raw hx n).symm.trans (q_raw hy n)⟩,fun l => ?_⟩
  have he := (e_at hx l).symm.trans (e_at hy l)
  refine ⟨congrArg Prod.fst he,?_⟩
  intro n
  rw [ticket,ticket,if_pos rfl,if_pos rfl]
  exact congrFun (congrArg Prod.snd he) n.1.1

theorem identical {i : ℕ} {a : HalfCoins} (hx : Loaded h v p i a) (hy : Loaded g v p i a) :
    (deck h p 2 i = deck g p 2 i ∧ EqualStart h g v p 2 i) ∧ ∀ l : Fin 2,
      (deck h p 1 (2*i+l.val) = deck g p 1 (2*i+l.val) ∧ EqualStart h g v p 1 (2*i+l.val)) ∧
        ∀ m : Fin 2, deck h p 0 (2*(2*i+l.val)+m.val) = deck g p 0 (2*(2*i+l.val)+m.val) ∧
          EqualStart h g v p 0 (2*(2*i+l.val)+m.val) := by
  exact ⟨⟨hx.1.symm.trans hy.1,fun n => (raw_at hx n).symm.trans (raw_at hy n)⟩,
    fun l => q_identical (q_at hx l) (q_at hy l)⟩

theorem q_unchanged {i : ℕ} {a : QuarterCoins} (hx : QuarterLoaded h v p i a) (hy : QuarterLoaded g v p i a) :
    QClose h g v p sd u u' i := by
  obtain ⟨⟨hd,hs⟩,hq⟩ := q_identical hx hy
  exact ⟨⟨hd,.inl hs⟩,fun l => ⟨(hq l).1,.inl (hq l).2⟩⟩

theorem unchanged {i : ℕ} {a : HalfCoins} (hx : Loaded h v p i a) (hy : Loaded g v p i a) :
    Close h g v p sd u u' i := by
  obtain ⟨⟨hd,hs⟩,hq⟩ := identical hx hy
  exact ⟨⟨hd,.inl hs⟩,fun l => q_unchanged (q_at hx l) (q_at hy l)⟩

theorem same_bank (v : CircuitVals) (p : PosN) (f : Stream) (z : Bank) (a b : List Query) :
    ∀ k i, Small p k i → deck (desk v p f z a) p k i = deck (desk v p f z b) p k i ∧
        EqualStart (desk v p f z a) (desk v p f z b) v p k i :=
  coordinates fun o j => identical (loadAt (desk_stock v p f z a o) j)
    (loadAt (desk_stock v p f z b o) j)

variable {i : ℕ} {a c : HalfCoins}

theorem peek {A I K : Type} {s : Side A I K} {x y : Sample A}
    (he : s.peek x = s.peek y) : x = y ∨ ¬ s.Dirty x ∧ ¬ s.Dirty y := by
  unfold Side.peek at he
  split_ifs at he <;> simp only [Prod.mk.injEq,Option.some.injEq,reduceCtorEq,and_false] at he
  all_goals first | contradiction | exact .inl (Prod.ext he.1 he.2) | exact .inr ⟨by assumption,by assumption⟩

theorem e_distinct (hx : ¬ eighth.Dirty (eighthAt h v p i)) : Distinct h v p 0 i := by
  intro n m e g
  rw [final_e,final_e,← eighth_eq,← eighth_eq] at e
  have he := (not_not.mp (not_or.mp hx).2) (node_inj e)
  simp only [ticket,↓reduceIte,he]

theorem e_compare (hd : eighth.peek (eighthAt h v p i) = eighth.peek (eighthAt g v p i))
    (hh : eighthAt h v p i ≠ eighthAt g v p i → Hidden sd p 0 i) :
    Related h g v p sd u u' 0 i := by
  refine ⟨congrArg Prod.fst hd,?_⟩
  by_cases e : eighthAt h v p i = eighthAt g v p i
  · refine .inl fun n => ?_
    rw [ticket,ticket,if_pos rfl,if_pos rfl]
    exact congrFun (congrArg Prod.snd e) n.1.1
  obtain ⟨ha,hb⟩ := (peek hd).resolve_left e
  exact .inr ⟨e_distinct ha,e_distinct hb,hh e,fun h => by cases h⟩

theorem q_distinct {a : QuarterCoins} (hx : QuarterLoaded h v p i a) {b : Bool}
    (hd : ¬ (quarter b).Dirty (asQuarter b a).2) : Distinct h v p 1 i := by
  intro n m e g
  rw [final_q,final_q,← quarter_eq h v p i hx,← quarter_eq h v p i hx,
    ← quarter_input b,← quarter_input b] at e
  have he := (not_not.mp (not_or.mp hd).2) (node_inj e)
  have heq : n.1 = m.1 := by cases b <;> simpa [quarterIndex] using he
  simp only [ticket,if_neg (by decide : (1:ℕ) ≠ 0),↓reduceIte,heq]

theorem h_distinct (hx : Loaded h v p i a) {b : Direction} (hd : ¬ (half b).Dirty (asSide b a).2) :
    Distinct h v p 2 i := by
  intro n m e g
  rw [final_h,final_h,← half_eq h v p i hx b,← half_eq h v p i hx b] at e
  have he := (not_not.mp (not_or.mp hd).2) (node_inj e)
  have heq : n = m := by
    rcases b with ⟨l,r⟩
    cases l <;> cases r <;> simpa [sideIndex,quarterIndex,Prod.ext_iff,and_assoc,and_left_comm,and_comm] using he
  rw [heq]

variable {aa cc : QuarterCoins}

theorem bottom_close (hx : QuarterLoaded h v p i aa) (hy : QuarterLoaded g v p i cc)
    (hd : aa.1 = cc.1) (hm : ∀ n, qRaw aa n = qRaw cc n)
    (hp : ∀ l, eighth.peek (select l aa.2.2) = eighth.peek (select l cc.2.2))
    (hh : ∀ l : Fin 2, Hidden sd p 0 (2*i+l.val)) :
    QClose h g v p sd u u' i := by
  refine ⟨⟨hx.1.symm.trans (hd.trans hy.1),.inl fun n =>
    (q_raw hx n).symm.trans ((hm n.1).trans (q_raw hy n))⟩,fun l => ?_⟩
  have he := hp l
  rw [e_at hx,e_at hy] at he
  exact e_compare he (fun _ => hh l)

theorem q_close (hx : QuarterLoaded h v p i aa) (hy : QuarterLoaded g v p i cc)
    (b : Bool) (ht : (asQuarter b aa).1 = (asQuarter b cc).1)
    (hp : (quarter b).peek (asQuarter b aa).2 = (quarter b).peek (asQuarter b cc).2)
    (hh : Hidden sd p 0 (2*i+b.toNat)) (hh' : Hidden sd p 1 i) :
    QClose h g v p sd u u' i := by
  rcases peek hp with he | ⟨ha,hc⟩
  · obtain rfl := (asQuarter b).injective (Prod.ext ht he)
    exact q_unchanged hx hy
  have he : (asQuarter b aa).2.1 = (asQuarter b cc).2.1 := congrArg (fun x : Peek QuarterTables => x.1) hp
  refine ⟨⟨hx.1.symm.trans ((q_visible b ht he (fun _ => False)).1.trans hy.1),.inr
    ⟨q_distinct hx ha,q_distinct hy hc,hh',fun h => by cases h⟩⟩,fun l => ?_⟩
  have hv : select l aa.2.2 = select l cc.2.2 ∨
      (select l aa.2.2).1 = (select l cc.2.2).1 ∧ ¬ eighth.Dirty (select l aa.2.2) ∧
      ¬ eighth.Dirty (select l cc.2.2) ∧ l.val = b.toNat := by
    have h1 := congrArg Prod.fst he
    have h2 := congrArg (fun x => x.2.1) he
    have h3 := (not_or.mp (not_or.mp ha).1).2
    have h4 := (not_or.mp (not_or.mp hc).1).2
    cases b <;> fin_cases l <;> first | exact .inl h1 | exact .inr ⟨h2,h3,h4,rfl⟩
  rw [e_at hx,e_at hy] at hv
  rcases hv with he | ⟨hd,h1,h2,hl⟩
  · exact e_compare (congrArg _ he) fun hn => (hn he).elim
  · exact ⟨hd,.inr ⟨e_distinct h1,e_distinct h2,hl.symm ▸ hh,fun h => by cases h⟩⟩

theorem q_same (hx : QuarterLoaded h v p i aa) (hy : QuarterLoaded g v p i cc)
    (he : aa = cc) : QClose h g v p sd u u' i := by
  subst cc
  exact q_unchanged hx hy

theorem upper_close (hx : Loaded h v p i a) (hy : Loaded g v p i c)
    (b : Direction) (ht : (asSide b a).1 = (asSide b c).1)
    (hp : (half b).peek (asSide b a).2 = (half b).peek (asSide b c).2)
    (he0 : Hidden sd p 0 (2*(2*i+b.1.toNat)+b.2.toNat))
    (hh : Hidden sd p 1 (2*i+b.1.toNat)) (hh' : Hidden sd p 2 i)
    (ho : Outside h v p u (i/2) ∧ Outside g v p u' (i/2)) :
    Close h g v p sd u u' i := by
  rcases peek hp with he | ⟨ha,hc⟩
  · obtain rfl := (asSide b).injective (Prod.ext ht he)
    exact unchanged hx hy
  have he : (asSide b a).2.1 = (asSide b c).2.1 := congrArg (fun x : Peek HalfTables => x.1) hp
  have hd : a.1 = c.1 := congrArg (fun z => z.2.2.2) he
  refine ⟨⟨hx.1.symm.trans (hd.trans hy.1),.inr
    ⟨h_distinct hx ha,h_distinct hy hc,hh',fun _ => ho⟩⟩,fun l => ?_⟩
  have hp' : (quarter b.2).peek ((asSide b a).2.1.2.1,(asSide b a).2.2) =
      (quarter b.2).peek ((asSide b c).2.1.2.1,(asSide b c).2.2) := by
    have ha' := (not_or.mp (not_or.mp ha).1).2
    have hc' := (not_or.mp (not_or.mp hc).1).2
    rw [Side.peek,Side.peek,if_neg ha',if_neg hc']
    exact congrArg (fun z => (z.2.1,none)) he
  have hs := (asQuarter false).injective
  have h1 := congrArg (fun z => z.2.1) ht
  have h2 := congrArg (fun z => z.2.2) ht
  have h3 := congrArg Prod.fst he
  rcases b with ⟨b,t⟩
  cases b <;> fin_cases l
  · exact q_close hx.2.2.1 hy.2.2.1 t h1 hp' he0 hh
  · exact q_same hx.2.2.2 hy.2.2.2 (hs (Prod.ext h2 h3))
  · exact q_same hx.2.2.1 hy.2.2.1 (hs (Prod.ext h2 h3))
  · exact q_close hx.2.2.2 hy.2.2.2 t h1 hp' he0 hh

theorem lower_close (hx : Loaded h v p i a) (hy : Loaded g v p i c)
    (hd : a.1 = c.1) (hm : ∀ n, halfRaw a n = halfRaw c n)
    (hq : ∀ l : Fin 2, QClose h g v p sd u u' (2*i+l.val)) :
    Close h g v p sd u u' i :=
  ⟨⟨hx.1.symm.trans (hd.trans hy.1),.inl fun n =>
    (raw_at hx n).symm.trans ((hm n).trans (raw_at hy n))⟩,hq⟩

end

/-! ## Pass from the three physical views to the coordinate relations. -/

section
variable {A : Type} {x y : Pool A} {j : OwnerSlot} {r : Direction × Direction} {k : Fin 2 × Direction} {a : Check}

def Links (x y : Pool A) (sd : List PairedVerify.Item) (u u' : Query → Prop) :=
  ∀ (v : CircuitVals) (p : PosN) (f : Stream) (ks ls : List Query),
    Ready (desk v p f (fun i => x.2 (p,i)) ks) (desk v p f (fun i => y.2 (p,i)) ls)
      v p sd u u'

def rootHit (j : OwnerSlot) (r : Direction × Direction) (x : Pool A) :=
  Realization.hit (atSlot j (asRoot r)) (half r.1) (half r.2) (Realization.address j 0 0) x

def halfHit (j : OwnerSlot) (k : Fin 2 × Direction) (x : Pool A) :=
  Realization.hit (atSlot j (asHalf k)) (quarter k.2.1) (quarter k.2.2) (Realization.address j 1 k.1.val) x

def quarterHit (j : OwnerSlot) (k : Fin 4) (x : Pool A) :=
  Realization.hit (atSlot j (asQuarterSite k)) eighth eighth (Realization.address j 2 k.val) x

theorem private_e (o : O p) (b : Fin 2) {l m : ℕ} (hl : l < 2) (hm : m < 2)
    (hh : ¬ CodeW.View.EdgeK (posU p.val) (hist sd p.val) 0 o.val 2 (2*(2*b.val+l)+m) 8) :
    Hidden sd p 0 (2*(2*(2*o.val+b.val)+l)+m) := by
  let i := 2*(2*(2*o.val+b.val)+l)+m
  change ¬ CodeW.View.EdgeK _ _ 0 (i/8) 2 (i%8) 8
  rw [show i/8 = o.val by unfold i;omega,
      show i%8 = 2*(2*b.val+l)+m by unfold i;omega]
  exact hh

theorem private_q (o : O p) (b : Fin 2) {l : ℕ} (hl : l < 2)
    (hh : ¬ CodeW.View.EdgeK (posU p.val) (hist sd p.val) 0 o.val 1 (2*b.val+l) 6) :
    Hidden sd p 1 (2*(2*o.val+b.val)+l) := by
  change ¬ CodeW.View.EdgeK _ _ 0 ((2*(2*o.val+b.val)+l)/4) 1 ((2*(2*o.val+b.val)+l)%4) 6
  rw [show (2*(2*o.val+b.val)+l)/4 = o.val by omega,
      show (2*(2*o.val+b.val)+l)%4 = 2*b.val+l by omega]
  exact hh

/-- A signature through an owner discloses both quarter ends on its
active half. With a private quarter on each side no signature took
that route. A fully disclosed half would also disclose that quarter. -/
theorem private_h (hh : Realization.HiddenRoot j r a) (b : Fin 2) :
    Hidden a.1 j.1 2 (2*j.2.val+b.val) := by
  let S := hist a.1 j.1.val
  let U := posU j.1.val
  have hide (t : Fin 2) : ∃ l < 2, ¬ CodeW.View.EdgeK U S 0 j.2.val 1 (2*t.val+l) 6 := by
    fin_cases t
    · exact ⟨r.1.1.toNat,by cases r.1.1 <;> decide,hh.1.1⟩
    · exact ⟨r.2.1.toNat,by cases r.2.1 <;> decide,hh.2.1⟩
  change ¬ CodeW.View.EdgeK U S 0 ((2*j.2.val+b.val)/2) 0 ((2*j.2.val+b.val)%2) 4
  rw [show (2*j.2.val+b.val)/2 = j.2.val by omega,show (2*j.2.val+b.val)%2 = b.val by omega]
  rintro (⟨c,hc,ho,_⟩ | he)
  · have hl : c.leaf 0 < 16 := CodeW.View.leaf_lt c 0
    obtain ⟨l,hl',hn⟩ := hide ⟨c.leaf 0/8,by omega⟩
    refine hn (.inl ⟨c,hc,ho,?_⟩)
    change c.leaf 0 / 4 = 2*(c.leaf 0/8)+l ∨ c.leaf 0/4 ^^^ 1 = 2*(c.leaf 0/8)+l ∧ _
    by_cases h : c.leaf 0 / 4 = 2*(c.leaf 0/8)+l
    · exact .inl h
    · exact .inr ⟨(S2795.Red.sib_iff ..).mpr ⟨by omega,h⟩,Nat.sub_le _ _⟩
  · obtain ⟨l,hl,hn⟩ := hide b
    refine hn (.inr ⟨by decide,fun t ht e => he.2 t ht ?_⟩)
    change t/4 = 2*b.val+l at e
    change t/8 = b.val
    omega

theorem hidden_q (o : O p) (b : Fin 2) (d : Direction) (l : Fin 2)
    (hh : Realization.HiddenHalf (slot p o) (b,d) a) :
    Hidden a.1 p 1 (2*(2*o.val+b.val)+l.val) := by
  apply private_q o b l.isLt
  have hide (t : Fin 2) : ∃ m < 2, ¬ CodeW.View.EdgeK (posU p.val) (hist a.1 p.val) 0 o.val 2
      (2*(2*b.val+t.val)+m) 8 := by
    fin_cases t
    · exact ⟨d.1.toNat,by cases d.1 <;> decide,hh.1⟩
    · exact ⟨d.2.toNat,by cases d.2 <;> decide,hh.2⟩
  rintro (⟨c,hc,ho,hr⟩ | he)
  · change c.leaf 0 / 4 = 2*b.val+l.val ∨ c.leaf 0/4 ^^^ 1 = 2*b.val+l.val ∧ _ at hr
    rw [S2795.Red.sib_iff] at hr
    obtain ⟨m,hm,hn⟩ := hide ⟨c.leaf 0/4%2,by omega⟩
    refine hn (.inl ⟨c,hc,ho,?_⟩)
    let j := 2*(2*b.val+c.leaf 0/4%2)+m
    change c.leaf 0 / 2 = j ∨ c.leaf 0/2 ^^^ 1 = j ∧ _
    by_cases h : c.leaf 0 / 2 = j
    · exact .inl h
    · exact .inr ⟨(S2795.Red.sib_iff ..).mpr ⟨by unfold j;omega,h⟩,Nat.sub_le _ _⟩
  · obtain ⟨m,hm,hn⟩ := hide l
    refine hn (.inr ⟨by decide,fun t ht e => he.2 t ht ?_⟩)
    change t/2 = 2*(2*b.val+l.val)+m at e
    change t/4 = 2*b.val+l.val
    omega

theorem excludes (r : Direction × Direction) (o : O p) (hx : Stock h v p o.val (x.2 (slot p o))) :
    Outside h v p (rootHit (slot p o) r x) o.val := by
  intro l t hbox
  refine ⟨(l,t),rfl,?_⟩
  rw [at_read]
  apply hit_root h v p o hx r (l,t)
  change PkF.Menu.Side _ _ 3 (2*(1*o.val+0)) l ∧ PkF.Menu.Side _ _ 3 (2*(1*o.val+0)+1) t
  rw [one_mul]; exact hbox

theorem root_link (hv : view (atSlot j (asRoot r)) (half r.1) (half r.2) x =
    view (atSlot j (asRoot r)) (half r.1) (half r.2) y) (hh : Realization.HiddenRoot j r a) :
    Links x y a.1 (rootHit j r x) (rootHit j r y) := by
  intro v p f ks ls
  let h := desk v p f (fun i => x.2 (p,i)) ks
  let g := desk v p f (fun i => y.2 (p,i)) ls
  apply coordinates
  intro o b
  have hx : Stock h v p o.val (x.2 (slot p o)) := desk_stock ..
  have hy : Stock g v p o.val (y.2 (slot p o)) := desk_stock ..
  by_cases hj : slot p o = j
  · subst j
    have he := here hv
    have ho : Outside h v p (rootHit (slot p o) r x) ((2*o.val+b.val)/2) ∧
        Outside g v p (rootHit (slot p o) r y) ((2*o.val+b.val)/2) := by
      rw [show (2*o.val+b.val)/2 = o.val by omega]
      exact ⟨excludes r o hx,excludes r o hy⟩
    have ht := private_h hh b
    fin_cases b
    · exact upper_close (loadAt hx 0) (loadAt hy 0) r.1 (congrArg (fun z => z.1.1) he)
        (congrArg (fun z => z.2.1) he)
        (private_e o 0 (l:=r.1.1.toNat) (m:=r.1.2.toNat) (by cases r.1.1 <;> decide)
          (by cases r.1.2 <;> decide) hh.1.2)
        (private_q o 0 (l:=r.1.1.toNat) (by cases r.1.1 <;> decide) hh.1.1) ht ho
    · exact upper_close (loadAt hx 1) (loadAt hy 1) r.2 (congrArg (fun z => z.1.2) he)
        (congrArg (fun z => z.2.2.1) he)
        (private_e o 1 (l:=r.2.1.toNat) (m:=r.2.2.toNat) (by cases r.2.1 <;> decide)
          (by cases r.2.2 <;> decide) hh.2.2)
        (private_q o 1 (l:=r.2.1.toNat) (by cases r.2.1 <;> decide) hh.2.1) ht ho
  · rw [(away hv).2 _ hj] at hx
    exact unchanged (loadAt hx b) (loadAt hy b)

theorem half_link (hv : view (atSlot j (asHalf k)) (quarter k.2.1) (quarter k.2.2) x =
    view (atSlot j (asHalf k)) (quarter k.2.1) (quarter k.2.2) y) (hh : Realization.HiddenHalf j k a) :
    Links x y a.1 (halfHit j k x) (halfHit j k y) := by
  intro v p f ks ls
  let h := desk v p f (fun i => x.2 (p,i)) ks
  let g := desk v p f (fun i => y.2 (p,i)) ls
  apply coordinates
  intro o b
  have hx : Stock h v p o.val (x.2 (slot p o)) := desk_stock ..
  have hy : Stock g v p o.val (y.2 (slot p o)) := desk_stock ..
  by_cases hj : slot p o = j
  · subst j
    have he := here hv
    rcases k with ⟨k,d⟩
    by_cases hb : b = k
    · subst b
      refine lower_close (loadAt hx k) (loadAt hy k) ?_ ?_ ?_
      · fin_cases k <;> exact congrArg (fun z => z.1.2.1.2.2) he
      · intro n
        have hm := congrFun (congrArg (fun z => z.2.2.2) he)
          (quarterIndex d.1 n.1,quarterIndex d.2 n.2)
        have hm' := (half_on (k,d) _ _).symm.trans (hm.trans (half_on (k,d) _ _))
        fin_cases k <;> rcases d with ⟨l,r⟩ <;> cases l <;> cases r <;> exact hm'
      · intro l
        have hv := hidden_q o k d l hh
        have h1 := (loadAt hx k).2.2
        have h2 := (loadAt hy k).2.2
        fin_cases l
        · refine q_close h1.1 h2.1 d.1 ?_ ?_
            (private_e o k (l:=0) (m:=d.1.toNat) (by decide) (by cases d.1 <;> decide) hh.1) hv
          · fin_cases k <;> exact congrArg (fun z => z.1.2.2.1) he
          · fin_cases k <;> exact congrArg (fun z => z.2.1) he
        · refine q_close h1.2 h2.2 d.2 ?_ ?_
            (private_e o k (l:=1) (m:=d.2.toNat) (by decide) (by cases d.2 <;> decide) hh.2) hv
          · fin_cases k <;> exact congrArg (fun z => z.1.2.2.2) he
          · fin_cases k <;> exact congrArg (fun z => z.2.2.1) he
    · have eq : select b (x.2 (slot p o)).2 = select b (y.2 (slot p o)).2 :=
        other_half hb (congrArg (fun z => z.1.2.1.2.1) he)
      have ha := loadAt hx b
      rw [eq] at ha
      exact unchanged ha (loadAt hy b)
  · rw [(away hv).2 _ hj] at hx
    exact unchanged (loadAt hx b) (loadAt hy b)


theorem quarter_link {k : Fin 4} (hv : view (atSlot j (asQuarterSite k)) eighth eighth x =
    view (atSlot j (asQuarterSite k)) eighth eighth y) (hh : Realization.HiddenQuarter j k a) :
    Links x y a.1 (quarterHit j k x) (quarterHit j k y) := by
  intro v p f ks ls
  let h := desk v p f (fun i => x.2 (p,i)) ks
  let g := desk v p f (fun i => y.2 (p,i)) ls
  apply coordinates
  intro o b
  have hx : Stock h v p o.val (x.2 (slot p o)) := desk_stock ..
  have hy : Stock g v p o.val (y.2 (slot p o)) := desk_stock ..
  by_cases hj : slot p o = j
  · subst j
    have he := here hv
    by_cases hb : b = group k
    · subst b
      let i := 2*o.val+(group k).val
      let X := select (group k) (x.2 (slot p o)).2
      let Y := select (group k) (y.2 (slot p o)).2
      have hd : X.1 = Y.1 := by fin_cases k <;> exact congrArg (fun z => z.1.2.1.2.2) he
      have ht : X.2.1 = Y.2.1 := by fin_cases k <;> exact congrArg (fun z => z.1.2.2.1) he
      have hc (l : Fin 2) :
          QClose h g v p a.1 (quarterHit (slot p o) k x) (quarterHit (slot p o) k y) (2*i+l.val) ∧
          ∀ n, quarterEnd (select l X.2.2) n = quarterEnd (select l Y.2.2) n := by
        have h1 := q_at (loadAt hx (group k)) l
        have h2 := q_at (loadAt hy (group k)) l
        by_cases hl : l = subGroup k
        · subst l
          have hd' : (select (subGroup k) X.2.2).1 = (select (subGroup k) Y.2.2).1 := by
            fin_cases k <;> exact congrArg (fun z => z.1.2.2.2.2) he
          have hm (n) : qRaw (select (subGroup k) X.2.2) n = qRaw (select (subGroup k) Y.2.2) n := by
            have hh' := congrFun (congrArg (fun z => z.2.2.2) he) n
            have hm := (quarter_on k _ n).symm.trans (hh'.trans (quarter_on k _ n))
            fin_cases k <;> exact hm
          refine ⟨bottom_close h1 h2 hd' hm ?_ ?_,fun n => ?_⟩
          · intro m
            fin_cases m
            · fin_cases k <;> exact congrArg (fun z => z.2.1) he
            · fin_cases k <;> exact congrArg (fun z => z.2.2.1) he
          · intro m
            apply private_e o (group k) (subGroup k).isLt m.isLt
            rw [show 2*(group k).val+(subGroup k).val = k.val by fin_cases k <;> rfl]
            fin_cases m
            · exact hh.1
            · exact hh.2
          · unfold quarterEnd
            rw [hd']
            exact congrArg (fun r => walk 6 (select (subGroup k) Y.2.2).1 (red r)) (hm n)
        · have eq : select l X.2.2 = select l Y.2.2 := by
            fin_cases k <;> fin_cases l <;>
              first | exact (hl rfl).elim | exact congrArg (fun z => z.1.2.2.2.1) he
          exact ⟨q_same h1 h2 eq,fun n => by rw [eq]⟩
      refine lower_close (loadAt hx (group k)) (loadAt hy (group k)) hd ?_ fun l => (hc l).1
      intro n
      change halfRaw X n = halfRaw Y n
      have h0 : quarterEnd X.2.2.1 n.1 = quarterEnd Y.2.2.1 n.1 := (hc 0).2 _
      have h1 : quarterEnd X.2.2.2 n.2 = quarterEnd Y.2.2.2 n.2 := (hc 1).2 _
      rw [halfRaw,halfRaw,h0,h1,ht]
    · have eq : select b (x.2 (slot p o)).2 = select b (y.2 (slot p o)).2 :=
        other_half hb (congrArg (fun z => z.1.2.1.2.1) he)
      have ha := loadAt hx b
      rw [eq] at ha
      exact unchanged ha (loadAt hy b)
  · rw [(away hv).2 _ hj] at hx
    exact unchanged (loadAt hx b) (loadAt hy b)

end

/-! ## Rename queries injectively so that higher reads keep their stream indices. -/

section
abbrev Turns := ℕ → ℕ → ℕ → Equiv.Perm Node
variable (e : Turns)

def last (k i : ℕ) := e k i (lengthAt k)

def nodeMove (c : NodeCall) : NodeCall :=
  if c.k = 0 then c else
  { c with a := last e (c.k-1) (2*c.i) c.a, b := last e (c.k-1) (2*c.i+1) c.b }

def edgeMove (a : GuardRead) : GuardRead :=
  { a with x := e (2-a.d.val) (2^(a.d.val+1)*a.owner.val+a.i.val) a.st.val a.x }

def move (q : Query) : Query :=
  match nodeFrame q with
  | some c => (nodeMove e c).q
  | none => match guardFrame q with
    | some a => (edgeMove e a).q
    | none => q

theorem ok {c : NodeCall} (hc : c.Ok) : (nodeMove e c).Ok := by
  rw [nodeMove]; split <;> exact hc

theorem move_node {c : NodeCall} (hc : c.Ok) : move e c.q = (nodeMove e c).q := by
  rw [move,PkG.nodeFrame_q hc]

theorem move_edge (a : GuardRead) : move e a.q = (edgeMove e a).q := by
  rw [move,(PkG.guard_apart a).1,guardFrame_q]

theorem move_msg (l : WotsLeaf) (a b : Node) : move e (msgQ l a b) = msgQ l a b := by
  have hn := (PkG.no_circuit (q := msgQ l a b) (by rw [Unsent4.msg_tag]; decide)).2.1
  have hg : guardFrame (msgQ l a b) = none := by
    refine decodeBy_none fun g _ e => ?_
    exact absurd (((PkG.tag_guard g).symm.trans (congrArg queryTag e)).trans
      (Unsent4.msg_tag ..)) (by decide)
  rw [move,hn,hg]

theorem injective : Function.Injective (move e) := by
  let r : Turns := fun k i s => (e k i s).symm
  suffices hh : Function.LeftInverse (move r) (move e) from hh.injective
  intro q
  cases hn : nodeFrame q with
  | some c =>
    obtain ⟨hc,rfl⟩ := decodeBy_spec hn
    rw [move_node e hc,move_node r (ok e hc)]
    have he : nodeMove r (nodeMove e c) = c := by
      by_cases hk : c.k = 0 <;> simp [nodeMove,hk,r,last]
    rw [he]
  | none =>
    cases hg : guardFrame q with
    | some a =>
      obtain ⟨_,rfl⟩ := decodeBy_spec hg
      rw [move_edge,move_edge,show edgeMove r (edgeMove e a) = a by simp [edgeMove,r]]
    | none => simp [move,hn,hg]

theorem leaf (v : CircuitVals) (q : Query) : fixedLeaf v (move e q) = fixedLeaf v q := by
  cases hn : nodeFrame q with
  | some c =>
    obtain ⟨hc,rfl⟩ := decodeBy_spec hn
    simp [move_node e hc,fixedLeaf,PkG.frame_node hc,PkG.frame_node (ok e hc)]
  | none =>
    cases hg : guardFrame q with
    | some a =>
      obtain ⟨_,rfl⟩ := decodeBy_spec hg
      simp [move_edge,fixedLeaf,GuardRead.frame_none]
    | none => simp [move,hn,hg]

theorem idx (ks : List Query) (q : Query) :
    (ks.map (move e)).idxOf (move e q) = ks.idxOf q := by
  induction ks with
  | nil => rfl
  | cons a t ih =>
    have he : (move e a == move e q) = (a == q) :=
      Bool.eq_iff_iff.mpr (by simp [(injective e).eq_iff])
    simp only [List.map_cons,List.idxOf_cons,he,ih]

theorem off (v : CircuitVals) (p : PosN) (f : Stream) (z z' : Bank) (ks : List Query)
    (q : Query) (hx : pick (wires v p) q = none) (hy : pick (wires v p) (move e q) = none) :
    desk v p f z' (ks.map (move e)) (move e q) = desk v p f z ks q := by
  simp only [desk,hx,hy,Option.map_none,Option.getD_none,Memo.oracle,Memo.answer,leaf,idx]

theorem high_node (v : CircuitVals) (p : PosN) (f : Stream) (z z' : Bank) (ks : List Query)
    (d : NodeCall) (hd : d.Ok) (hk : 3 ≤ d.k) :
    desk v p f z' (ks.map (move e)) (move e d.q) = desk v p f z ks d.q := by
  refine off e v p f z z' ks _ (Upper.separate d hd hk) ?_
  rw [move_node e hd]
  exact Upper.separate _ (ok e hd) (by rw [nodeMove]; split <;> exact hk)

theorem high_msg (v : CircuitVals) (p : PosN) (f : Stream) (z z' : Bank) (ks : List Query)
    (l : WotsLeaf) (a b : Node) :
    desk v p f z' (ks.map (move e)) (msgQ l a b) = desk v p f z ks (msgQ l a b) := by
  have hn : pick (wires v p) (msgQ l a b) = none := by
    refine Option.eq_none_iff_forall_ne_some.mpr fun i hi => ?_
    have he : global v ⟨p,i⟩ = msgQ l a b := (pick_eq (wires v p)).mp hi
    have hh := tag v ⟨p,i⟩
    rw [he,Unsent4.msg_tag] at hh
    exact absurd hh (by decide)
  have he := off e v p f z z' ks _ hn (by rw [move_msg]; exact hn)
  rwa [move_msg] at he

def transport (h : Hash) (v : CircuitVals) (p : PosN) : Map where
  node := last e
  key := move e
  domain := fun q => ∀ d : NodeCall, d.Ok → 0 < d.k → q = d.q → Box h (ctx v p) d
  safe := fun _ => True

structure Laws (h g : Hash) (v : CircuitVals) (p : PosN) (sd : List PairedVerify.Item)
    (u u' : Query → Prop) : Prop where
  high : ∀ k i, 3 ≤ k → last e k i = Equiv.refl _
  paths : ∀ k i s, Small p k i → s ≤ lengthAt k → ∀ n,
    e k i s (trk h v p k i s n) = trk g v p k i s n
  fixed : ∀ k i, Small p k i → EqualStart h g v p k i → last e k i = Equiv.refl _
  ready : Ready h g v p sd u u'
  nodes : ∀ d : NodeCall, d.Ok → 3 ≤ d.k → ans g (move e d.q) = ans h d.q
  messages : ∀ l a b, ans g (msgQ l a b) = ans h (msgQ l a b)

theorem choose_turns (v : CircuitVals) (p : PosN) (f : Stream) (z z' : Bank) (ks : List Query)
    (hr : ∀ ls, Ready (desk v p f z ks) (desk v p f z' ls) v p sd u u') :
    ∃ e, Laws e (desk v p f z ks) (desk v p f z' (ks.map (move e))) v p sd u u' := by
  let h := desk v p f z ks
  let g := desk v p f z' []
  let e : Turns := fun k i s =>
    if ha : Small p k i ∧ s ≤ lengthAt k then
      (perm_spec ha.2 (hr [] k i ha.1)).choose else Equiv.refl _
  let ls := ks.map (move e)
  refine ⟨e,?_,?_,?_,hr ls,high_node e v p f z z' ks,high_msg e v p f z z' ks⟩
  · intro k i hk
    exact dif_neg fun ha => (Nat.not_lt.mpr hk) ha.1.1
  · intro k i s hi hs n
    obtain ⟨hd,hc⟩ := same_bank v p f z' [] ls k i hi
    have he := (perm_spec hs (hr [] k i hi)).choose_spec.1 n
    rw [show e k i s = _ from dif_pos (show Small p k i ∧ s ≤ lengthAt k from ⟨hi,hs⟩),he]
    exact along hs hd (hc n)
  · intro k i hi he
    have hc := (same_bank v p f z' [] ls k i hi).2
    unfold last
    dsimp only [e]
    rw [dif_pos ⟨hi,le_rfl⟩]
    exact (perm_spec le_rfl (hr [] k i hi)).choose_spec.2 fun n => (he n).trans (hc n).symm

end

/-! ## Transport guard chains, quarter calls and internal pairs. -/

section
theorem small_spec {k i : ℕ} (hk : Small p k i) :
    i / 2^(2-k+1) < posU p.val ∧ 2-(2-k) = k := by
  obtain ⟨hk,hi⟩ := hk
  have he : K0-k = (2-k+1)+posULog p.val := by omega
  rw [he,pow_add] at hi
  exact ⟨Nat.div_lt_of_lt_mul hi,by omega⟩

theorem finish {k : ℕ} (hk : k < 3) (i : ℕ) (r : Raw) :
    (ctx v p).finish k i r =
      ftsChainSaveM 16 p.val 0 (i/2^(2-k+1)) (2-k) (i%2^(2-k+1)) 0 (chainNodeOf r) := by
  rw [(below_ctx ..).finish]
  interval_cases k <;> rfl

theorem chain_asked (e : Turns) {k i : ℕ} (hi : Small p k i) {q r : Query}
    (ht : ∀ s ≤ lengthAt k, e k i s (path h p k i q s) = path g p k i r s) :
    ∀ n s, s+n ≤ lengthAt k →
    asked g (ftsChainM p.val 0 (i/2^(2-k+1)) (2-k) (i%2^(2-k+1)) s n (path g p k i r s)) =
      (asked h (ftsChainM p.val 0 (i/2^(2-k+1)) (2-k) (i%2^(2-k+1)) s n (path h p k i q s))).map (move e)
  | 0,_,_ => by rw [ftsChainM,ftsChainM,asked_pure,asked_pure,List.map_nil]
  | n+1,s,hs => by
    obtain ⟨ho,hk⟩ := small_spec hi
    let a : GuardRead := ⟨p,⟨_,ho⟩,⟨2-k,by omega⟩,⟨i%2^(2-k+1),Nat.mod_lt _ (by positivity)⟩,
      ⟨s,show s < lengthAt k by omega⟩,path h p k i q s⟩
    have hm := move_edge e a
    simp only [edgeMove,a,GuardRead.q,hk,Nat.div_add_mod,ht s (by omega)] at hm
    have ih := chain_asked e hi ht n (s+1) (by omega)
    rw [path_succ,path_succ] at ih
    simp only [ftsChainM,asked_bind,asked_hQuery,evalWithAnswerFn_hQuery,List.singleton_append,
      List.map_cons]
    exact congrArg₂ List.cons hm.symm ih

variable {e : Turns} (L : Laws e h g v p sd u u')
local notation "F" => transport e h v p
include L

theorem Laws.tip (i : ℕ) (hi : Small p 0 i) (n : Digit) :
    last e 0 i (PkF.Menu.eighth h C i n) = PkF.Menu.eighth g C i n := by
  have he := L.paths 0 i _ hi le_rfl ((n,0),(0,0))
  rw [final_e,final_e] at he; exact he

theorem Laws.quarter (i : ℕ) (hi : Small p 1 i) (n : QuarterIndex) :
    last e 1 i (PkF.Menu.quarter h C i n) = PkF.Menu.quarter g C i n := by
  have he := L.paths 1 i _ hi le_rfl (n,(0,0))
  rw [final_q,final_q] at he; exact he

omit L in
theorem child_width {k i : ℕ} (hk : 0 < k) (hle : k ≤ K0)
    (hi : i < 2^(K0-k)) : 2*i+1 < 2^(K0-(k-1)) := by
  rw [show K0-(k-1) = K0-k+1 by omega,pow_succ]; omega

theorem Laws.low {k i : ℕ} (hi : Small p k i) (n : V) :
    (F).Entry h g C k i (ticket h v p k i n) (ticket g v p k i n) := by
  intro _
  have eq : move e (ticket h v p k i n) = ticket g v p k i n := by
    obtain ⟨hk,hi⟩ := hi
    have hc := below_ctx v p
    interval_cases k
    · rw [Nat.sub_zero,pow_add,Nat.mul_comm] at hi
      let a : Tip := ⟨p,i,n.1.1.val,hi,n.1.1.isLt⟩
      simp only [ticket,↓reduceIte,hc.ask _ (show 0 < K0 by omega),hc.lv]
      exact move_node e (a.ok v)
    · have hlt : 1 < K0 := by omega
      have hh := child_width (p:=p) (by decide : 0 < 1) hlt.le hi
      have e1 := L.tip (2*i) ⟨by decide,Nat.lt_of_succ_lt hh⟩ n.1.1
      have e2 := L.tip (2*i+1) ⟨by decide,hh⟩ n.1.2
      let c : NodeCall := ⟨T,1,i,0,PkF.Menu.eighth h C (2*i) n.1.1,PkF.Menu.eighth h C (2*i+1) n.1.2⟩
      have hck : c.Ok := ⟨⟨hlt,hi⟩,STree.nCap_pos _,fun _ => rfl⟩
      simp only [ticket,if_neg (by decide : (1:ℕ) ≠ 0),↓reduceIte,hc.ask _ hlt,← e1,← e2]
      exact move_node e hck
    · have hlt : 2 < K0 := by omega
      have hh := child_width (p:=p) (by decide : 0 < 2) hlt.le hi
      have e1 := L.quarter (2*i) ⟨by decide,Nat.lt_of_succ_lt hh⟩ n.1
      have e2 := L.quarter (2*i+1) ⟨by decide,hh⟩ n.2
      let c : NodeCall := ⟨T,2,i,0,PkF.Menu.quarter h C (2*i) n.1,PkF.Menu.quarter h C (2*i+1) n.2⟩
      have hck : c.Ok := ⟨⟨hlt,hi⟩,STree.nCap_pos _,fun _ => rfl⟩
      simp only [ticket,if_neg (by decide : (2:ℕ) ≠ 0),if_neg (by decide : (2:ℕ) ≠ 1),hc.ask _ hlt,← e1,← e2]
      exact move_node e hck
  have he := L.paths k i _ hi le_rfl n
  have ha := chain_asked e hi (q:=ticket h v p k i n) (r:=ticket g v p k i n)
    (fun s hs => L.paths k i s hi hs n) (lengthAt k) 0 (by omega)
  simp only [Map.nodeAt,asked_bind,asked_hQuery,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,
    finish hi.1,PkF.Reset.Place.finish_save,SignU.Save.save_tape _ _ _ _ _ _ (Nat.zero_le _),List.singleton_append,List.map_cons]
  refine ⟨Prod.ext he.symm he.symm,congrArg₂ List.cons eq.symm ha,fun _ _ => trivial⟩

theorem Laws.join {k i : ℕ} (hk : 0 < k) (hlt : k < K0) (hi : i < 2^(K0-k))
    (a b : Node) : (F).Entry h g C k i ((C).ask k i 0 a b)
      ((C).ask k i 0 (last e (k-1) (2*i) a) (last e (k-1) (2*i+1) b)) := by
  match k with
  | 0 => omega
  | 1 =>
    let c : NodeCall := ⟨T,1,i,0,a,b⟩
    have hc : c.Ok := ⟨⟨hlt,hi⟩,STree.nCap_pos _,fun _ => rfl⟩
    intro hq
    have hm : Box h C c := hq ((C).ask 1 i 0 a b) List.mem_cons_self c hc hk
      (by rw [(below_ctx v p).ask _ hlt]; rfl)
    obtain ⟨l,hl⟩ := hm.1.1 rfl
    obtain ⟨r,hr⟩ := hm.2.1 rfl
    change PkF.Menu.eighth h C (2*i) l = a at hl
    change PkF.Menu.eighth h C (2*i+1) r = b at hr
    subst a b
    have hh := child_width (p:=p) hk hlt.le hi
    have h1 := L.tip (2*i) ⟨by decide,Nat.lt_of_succ_lt hh⟩ l
    have h2 := L.tip (2*i+1) ⟨by decide,hh⟩ r
    rw [show 1-1=0 from rfl,h1,h2]
    have he := L.low (k:=1) ⟨by decide,hi⟩ ((l,r),(0,0))
    simp only [ticket,if_neg (by decide : (1:ℕ) ≠ 0),↓reduceIte] at he
    exact he hq
  | 2 =>
    let c : NodeCall := ⟨T,2,i,0,a,b⟩
    have hc : c.Ok := ⟨⟨hlt,hi⟩,STree.nCap_pos _,fun _ => rfl⟩
    intro hq
    have hm : Box h C c := hq ((C).ask 2 i 0 a b) List.mem_cons_self c hc hk
      (by rw [(below_ctx v p).ask _ hlt]; rfl)
    obtain ⟨l,hl⟩ := hm.1.2.1 rfl
    obtain ⟨r,hr⟩ := hm.2.2.1 rfl
    change PkF.Menu.quarter h C (2*i) l = a at hl
    change PkF.Menu.quarter h C (2*i+1) r = b at hr
    subst a b
    have hh := child_width (p:=p) hk hlt.le hi
    have h1 := L.quarter (2*i) ⟨by decide,Nat.lt_of_succ_lt hh⟩ l
    have h2 := L.quarter (2*i+1) ⟨by decide,hh⟩ r
    rw [show 2-1=1 from rfl,h1,h2]
    have he := L.low (k:=2) ⟨by decide,hi⟩ (l,r)
    simp only [ticket,if_neg (by decide : (2:ℕ) ≠ 0),if_neg (by decide : (2:ℕ) ≠ 1)] at he
    exact he hq
  | k+3 =>
    let c : NodeCall := ⟨T,k+3,i,0,a,b⟩
    have hc : c.Ok := ⟨⟨hlt,hi⟩,STree.nCap_pos _,fun _ => rfl⟩
    rw [(below_ctx ..).ask _ hlt]
    have hm : move e c.q = (ctxOf v T).ask (k+3) i 0 (last e (k+3-1) (2*i) a)
        (last e (k+3-1) (2*i+1) b) := move_node e hc
    rw [← hm]
    change (F).Entry h g C (k+3) i c.q (move e c.q)
    intro _
    have he := L.nodes c hc (by change 3 ≤ k+3;omega)
    unfold ans at he
    simp only [Map.nodeAt,asked_bind,asked_hQuery,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,
      (below_ctx ..).finish]
    refine ⟨?_,rfl,fun _ _ => trivial⟩
    change (merkleNodeOf (g (move e c.q)),(0:Node)) = Prod.map (last e (k+3) i) (last e (k+3) i)
      (merkleNodeOf (h c.q),0)
    rw [L.high _ _ (by omega),he]; rfl

end

/-! ## Transport the entire search and identify its output and first reads. -/

section
variable {e : Turns} (L : Laws e h g v p sd u u')
local notation "F" => transport e h v p
include L

open PkF.Reset.Place (Width width_ok)
theorem Laws.respects (k i b : ℕ) (hb : b = 1 ∨ 4 ≤ k) : (F).respects k i b := by
  intro l r
  rcases hb with rfl|hk
  · simp [S2769.agree,Nat.mod_one]
  · simp only [transport,L.high (k-1) _ (by omega),Equiv.refl_apply]

theorem Laws.cover : ∀ t k i, k < K0 → i < 2^(K0-k) → All Width t k i →
    (F).Covers h g C t k i
  | .tip n,k,i,hk,hi,ht => by
    obtain ⟨rfl,rfl⟩ := ht
    intro m hm
    have he := L.low (k:=0) ⟨by decide,hi⟩ ((⟨m,hm⟩,0),(0,0))
    simp only [ticket,↓reduceIte] at he
    exact he
  | .join b n l r,k,i,hk,hi,ht => by
    have hk0 : 0 < k := ht.1.1
    have hj := child_width (p:=p) hk0 hk.le hi
    exact ⟨L.respects k i b ht.1.2,L.join hk0 hk hi,
      Laws.cover l _ _ (by omega) (by omega) ht.2.1,Laws.cover r _ _ (by omega) hj ht.2.2⟩

theorem Laws.plan :
    evalWithAnswerFn g (treeProg v T) = (evalWithAnswerFn h (treeProg v T)).map ((F).duo K0 0) ∧
    asked g (treeProg v T) = (asked h (treeProg v T)).map (move e) := by
  have hd : ∀ q ∈ asked h (treeProg v T), (F).domain q := by
    rintro q hq d hc hk rfl
    exact Upper.AuditLog.boxed hc hq
  suffices hh : (F).Run h g (treeProg v T) (treeProg v T) (Option.map ((F).duo K0 0)) from
    ⟨(hh hd).1,(hh hd).2.1⟩
  let A := judgeU (skipOK (ftsLeaf p).l.val) (ftsLeaf p).l.val 0
  have hu : 4 ≤ posULog p.val := Nat.le_add_right _ _
  have eq : treeProg v T = fullU C A (T).shape K0 := by
    rw [treeProg,up_fts]
    simp only [realU,ftsLeaf_sub,PkF.Menu.ctx,A]; rfl
  have ht : All Width (T).shape K0 0 := width_ok _ _ _ _
  rw [eq]
  cases et : (T).shape with
  | tip => rw [et] at ht; exact absurd ht.2 (by omega)
  | join b n l r =>
    rw [et] at ht
    have hj : 2^(K0-(K0-1)) = 2 := by rw [show K0-(K0-1) = 1 by omega]; rfl
    refine Map.full A (L.respects K0 0 b (.inr (by omega)))
      (L.cover l _ _ (by omega) (by rw [hj];decide) ht.2.1)
      (L.cover r _ _ (by omega) (by rw [hj];decide) ht.2.2) ?_
    intro z t _
    have hh := Unsent4.ask_root (ftsLeaf p) (ctxOf v T) 0 0 z t
    rw [ftsLeaf_sub] at hh
    have hq : (C).ask K0 0 0 z t = msgQ (ftsLeaf p) z t := hh
    have hg := L.messages (ftsLeaf p) z t
    unfold ans at hg
    simp only [transport,L.high (K0-1) _ (by omega),Equiv.refl_apply,hq,asked_hQuery,
      List.map_singleton,move_msg,evalWithAnswerFn_hQuery,hg,id,implies_true,and_self]

omit L
variable {w w' : Plant}

/-- Associate an actual key with its answer from the physical table. -/
structure Actual (w : Plant) (h : Hash) (v : CircuitVals) (p : PosN) : Prop where
  vals : w.vals = v
  read : ∀ q ∈ logOf w p, ans h q = stream (w.sr (.fts p)) ((logOf w p).idxOf q)
  menu : ∀ d : NodeCall, d.Ok → 0 < d.k → d.q ∈ logOf w p → Box h (ctx v p) d

theorem Given.actual (hx : Given w p v f z) : Actual w (desk v p f z (logOf w p)) v p := by
  refine ⟨hx.vals,fun _ hm => hx.read hm,?_⟩
  intro d hd hk hm
  obtain rfl := hx.vals
  have ht := (PkF.HT.Trace.mem_tape (fixedLeaf w.vals) (stream (w.sr T))
    (treeProg w.vals T) [] hm).resolve_left List.not_mem_nil
  exact Upper.AuditLog.boxed hd (hx.real.2.symm ▸ ht)

structure Sync (w w' : Plant) (p : PosN) (sd : List PairedVerify.Item) (u u' : Query → Prop)
    (v : CircuitVals) (h g : Hash) (e : Turns) : Prop where
  left : Actual w h v p
  right : Actual w' g v p
  law : Laws e h g v p sd u u'
  chosen : pairA w'.vals (w'.sr (.fts p)) (.fts p) =
    (pairA w.vals (w.sr (.fts p)) (.fts p)).map ((transport e h v p).duo (posULog p.val+3) 0)
  reads : logOf w' p = (logOf w p).map (move e)

def Aligned (w w' : Plant) (sd : List PairedVerify.Item) (u u' : Query → Prop) :=
  ∀ p, ∃ v h g e, Sync w w' p sd u u' v h g e

theorem align {adv : Adversary Sizes69} {Q : ℕ} {b : Bounds adv Q} (hb : wide b)
    {x y : Pool (Base b)} (he : x.1 = y.1) (hl : Links x y sd u u') :
    Aligned (play hb x).w (play hb y).w sd u u' := by
  intro p
  let w := (play hb x).w
  let w' := (play hb y).w
  let f := x.1.1.sr (.fts p)
  let a := fun i => x.2 (p,i)
  let c := fun i => y.2 (p,i)
  let ks := logOf w p
  have hx : Given w p w.vals f a := given hb x p
  have hv : w'.vals = w.vals := (same hb he).vals.symm
  have hy : Given w' p w.vals f c := by
    unfold f; rw [← hv,he]; exact given hb y p
  obtain ⟨e,hlaw⟩ := choose_turns w.vals p f a c ks (hl w.vals p f ks)
  obtain ⟨ho,ht⟩ := hlaw.plan
  let ls := ks.map (move e)
  have heq : (asked (desk w.vals p f c ls) (treeProg w.vals (.fts p))).foldl (Memo.insert (fixedLeaf w.vals)) [] = ls := by
    rw [ht,hx.real.2,← List.map_nil (f := move e),PkF.Transport.fold_map _ _ (injective e)
      (leaf e w.vals),treeRun,fold_run]
    rfl
  obtain ⟨hp,hk⟩ := hy.identify ls ((Memo.callsOf_once ..).map (injective e)) heq
  have hh := hy.actual
  rw [hk] at hh
  exact ⟨_,_,_,_,hx.actual,hh,hlaw,hp.trans (ho.trans (congrArg _ hx.real.1)),hk⟩

end

/-! ## Recover the selected inputs and the actual guard predecessors. -/

section
variable {e : Turns} {w w' : Plant} (S : Sync w w' p sd u u' v h g e)
local notation "F" => transport e h v p

def childMap (e : Turns) (k i : ℕ) (a : ℕ × Pair) : ℕ × Pair :=
  if k = 0 then a else (a.1,last e (k-1) (2*i) a.2.1,last e (k-1) (2*i+1) a.2.2)

include S

theorem Sync.selected {k i : ℕ} (hk : k < K0) (hi : i < 2^(K0-k)) :
    w'.selected T k i = (w.selected T k i).map ((F).tree k i) := by
  rw [Plant.selected,chosenA,S.chosen,Plant.selected,chosenA]
  cases pairA w.vals (w.sr T) T with
  | none => rfl
  | some a => exact (F).sub a (K0-k-1) _ _ (by change _ = K0;omega) hi

theorem Sync.any_selected (k i : ℕ) :
    ∃ j, w'.selected T k i = (w.selected T k i).map ((F).tree k j) := by
  rw [Plant.selected,chosenA,S.chosen,Plant.selected,chosenA]
  cases pairA w.vals (w.sr T) T with
  | none => exact ⟨0,rfl⟩
  | some a => exact (F).sub_map a K0 k i

theorem Sync.upper (k i : ℕ) (hk : 3 ≤ k) :
    (w'.selected T k i).map VT.val = (w.selected T k i).map VT.val := by
  obtain ⟨j,hj⟩ := S.any_selected k i
  rw [hj,Option.map_map]
  exact congrArg (fun f => Option.map f _) (funext fun z =>
    ((F).val k j z).trans (by rw [transport]; exact congrArg (· z.val) (S.law.high _ _ hk)))

theorem Sync.nonce (i : ℕ) :
    (w'.input T 0 i).map Prod.fst = (w.input T 0 i).map Prod.fst := by
  obtain ⟨j,hj⟩ := S.any_selected 0 i
  rw [Plant.input,Plant.input,hj,S.left.vals,S.right.vals]
  cases w.selected T 0 i with
  | none => rfl
  | some z => cases z <;> rfl

theorem Sync.input {k i : ℕ} (hk : k < K0) (hi : i < 2^(K0-k)) :
    w'.input T k i = (w.input T k i).map (childMap e k i) := by
  rw [Plant.input,Plant.input,S.selected hk hi,S.left.vals,S.right.vals]
  cases ha : w.selected T k i with
  | none => rfl
  | some a =>
    by_cases hz : k = 0
    · subst k
      rw [Nat.sub_zero,pow_add,Nat.mul_comm] at hi
      obtain ⟨x,n,m,rfl,_⟩ := PkF.low w p i hi ha
      simp only [Option.map_some,Option.bind_some,Map.tree,madeOf,Option.map_map]
      rfl
    · cases a with
      | low => simp [Map.tree,madeOf,STree.inputs,hz]
      | up =>
        simp only [Option.map_some,Option.bind_some,Map.tree,madeOf,childMap,if_neg hz,Map.val]
        rfl

omit S

theorem Actual.hash (A : Actual w h v p) {q : Query} (hm : q ∈ logOf w p) :
    ans (w.searchHash T) q = ans h q := by
  rw [A.read _ hm]
  simp only [ans,Plant.searchHash,Memo.oracle,Memo.answer,Memo.callsOf_fresh hm,Option.getD_none]
  rfl

variable {k i n : ℕ} {l r : Node}

theorem selected_node (hi : Small p k i) (ha : w.input T k i = some (n,l,r)) :
    NodeCall.Ok ⟨T,k,i,n,l,r⟩ ∧ (k = 0 → n < 3 ∧ (l,r) = (ctxOf w.vals T).lv 0 i) ∧
      (k ≠ 0 → n = 0) := by
  obtain ⟨hk,hi⟩ := hi
  obtain ⟨a,hs,hh⟩ := Option.bind_eq_some_iff.mp ha
  interval_cases k
  · rw [Nat.sub_zero,pow_add,Nat.mul_comm] at hi
    obtain ⟨x,m,b,rfl,hm⟩ := PkF.low w p _ hi hs
    rw [SignU.low_inputs _ _ hi] at hh
    obtain ⟨rfl,he⟩ := Prod.mk.inj (Option.some.inj hh)
    refine ⟨⟨⟨Nat.zero_lt_succ _,?_⟩,hm,?_⟩,fun _ => ⟨hm,he.symm⟩,by simp⟩
    · change i < 2^(K0-0)
      rw [Nat.sub_zero,pow_add,Nat.mul_comm]; exact hi
    · change (T).inputs 0 i = none → _
      rw [STree.inputs,dif_pos ⟨rfl,hi⟩]; simp
  · cases a with
    | low => simp [madeOf,STree.inputs] at hh
    | up =>
      have hn : n = 0 := (Prod.mk.inj (Option.some.inj hh)).1.symm
      subst n
      exact ⟨⟨⟨by change 1 < K0;omega,hi⟩,STree.nCap_pos _,fun _ => rfl⟩,by simp,fun _ => rfl⟩
  · cases a with
    | low => simp [madeOf,STree.inputs] at hh
    | up =>
      have hn : n = 0 := (Prod.mk.inj (Option.some.inj hh)).1.symm
      subst n
      exact ⟨⟨⟨by change 2 < K0;omega,hi⟩,STree.nCap_pos _,fun _ => rfl⟩,by simp,fun _ => rfl⟩

theorem input_read (hi : Small p k i) (ha : w.input T k i = some (n,l,r)) :
    (T).ask k i n l r ∈ logOf w p := by
  have hc := (selected_node hi ha).1
  have hk := hi.1
  exact PkF.Menu.recorded_mem (PkF.Menu.logged (by omega) hi.2 ha _ (List.mem_append_left _ List.mem_cons_self))
    (by rw [fixedLeaf,show Red.frame ((T).ask k i n l r) = none from PkG.frame_node hc])
    (PkG.tag_node ⟨T,k,i,n,l,r⟩)

theorem Actual.line (A : Actual w h v p) (hi : Small p k i)
    (ha : w.input T k i = some (n,l,r)) (s : ℕ) (hs : s ≤ lengthAt k) :
    path (w.searchHash T) p k i ((T).ask k i n l r) s =
    path h p k i ((T).ask k i n l r) s := by
  induction s with
  | zero => exact congrArg chainNodeOf (A.hash (input_read hi ha))
  | succ s ih =>
    rw [path_succ,path_succ,← ih (by omega)]
    let d := 2-k
    let m := 2^(d+1)
    have hd : d < 3 := by unfold d;omega
    let a : GuardRead := ⟨p,⟨_,(small_spec hi).1⟩,⟨d,hd⟩,⟨i%m,Nat.mod_lt _ (by positivity)⟩,
      ⟨s,hs⟩,path (w.searchHash T) p k i ((T).ask k i n l r) s⟩
    apply congrArg chainNodeOf
    apply A.hash
    have hk := hi.1
    refine PkF.Menu.recorded_mem (PkF.Menu.logged (by omega) hi.2 ha a.q ?_)
      (by change fixedLeaf w.vals a.q = none; rw [fixedLeaf,a.frame_none]) (PkG.tag_guard a)
    apply List.mem_append_right
    have he := finish (v:=w.vals) (p:=p) hk i (w.searchHash T ((T).ask k i n l r))
    rw [(below_ctx ..).finish] at he
    rw [he,SignU.Save.save_tape _ _ _ _ _ _ (Nat.zero_le _)]
    exact PkF.Reset.Place.chain_mem _ _ _ _ _ _ s _ hs

include S

theorem Sync.ticket (hi : Small p k i) (ha : w.input T k i = some (n,l,r)) :
    ∃ j, (T).ask k i n l r = ticket h v p k i j ∧
      (let b := childMap e k i (n,l,r)
       (T).ask k i b.1 b.2.1 b.2.2 = ticket g v p k i j) := by
  obtain ⟨hc,hl,hr⟩ := selected_node hi ha
  obtain ⟨hk,hi⟩ := hi
  have hb := below_ctx v p
  interval_cases k
  · obtain ⟨hn,he⟩ := hl rfl
    rw [S.left.vals] at he
    refine ⟨((⟨n,hn⟩,0),(0,0)),?_⟩
    simp only [Rename.ticket,childMap,↓reduceIte,hb.lv,hb.ask _ (show 0 < K0 by omega),← he]
    exact ⟨rfl,rfl⟩
  · obtain rfl := hr (by decide)
    have hm := S.left.menu _ hc (by exact Nat.zero_lt_succ _) (input_read ⟨hk,hi⟩ ha)
    obtain ⟨a,ea⟩ := hm.1.1 rfl
    obtain ⟨b,eb⟩ := hm.2.1 rfl
    change PkF.Menu.eighth h C (2*i) a = l at ea
    change PkF.Menu.eighth h C (2*i+1) b = r at eb
    subst l r
    have hh := child_width (p:=p) (by decide : 0 < 1) (by omega) hi
    have h1 := S.law.tip (2*i) ⟨by decide,Nat.lt_of_succ_lt hh⟩ a
    have h2 := S.law.tip (2*i+1) ⟨by decide,hh⟩ b
    refine ⟨((a,b),(0,0)),?_⟩
    simp only [Rename.ticket,childMap,if_neg (by decide : (1:ℕ) ≠ 0),↓reduceIte,
      hb.ask _ (show 1 < K0 by omega),show 1-1=0 from rfl,h1,h2]
    exact ⟨rfl,rfl⟩
  · obtain rfl := hr (by decide)
    have hm := S.left.menu _ hc (by exact Nat.zero_lt_succ _) (input_read ⟨hk,hi⟩ ha)
    obtain ⟨a,ea⟩ := hm.1.2.1 rfl
    obtain ⟨b,eb⟩ := hm.2.2.1 rfl
    change PkF.Menu.quarter h C (2*i) a = l at ea
    change PkF.Menu.quarter h C (2*i+1) b = r at eb
    subst l r
    have hh := child_width (p:=p) (by decide : 0 < 2) (by omega) hi
    have h1 := S.law.quarter (2*i) ⟨by decide,Nat.lt_of_succ_lt hh⟩ a
    have h2 := S.law.quarter (2*i+1) ⟨by decide,hh⟩ b
    refine ⟨(a,b),?_⟩
    simp only [Rename.ticket,childMap,if_neg (by decide : (2:ℕ) ≠ 0),if_neg (by decide : (2:ℕ) ≠ 1),
      hb.ask _ (show 2 < K0 by omega),show 2-1=1 from rfl,h1,h2]
    exact ⟨rfl,rfl⟩

end

/-! ## A disclosed path has the same values. This fixes signatures and message words. -/

section
variable {e : Turns} {w w' : Plant} (S : Sync w w' p sd u u' v h g e)
local notation "F" => transport e h v p

def steps (w : Plant) (p : PosN) (k i s : ℕ) :=
  (w.input (.fts p) k i).map fun a =>
    path (w.searchHash (.fts p)) p k i ((STree.fts p).ask k i a.1 a.2.1 a.2.2) s

theorem steps_eq (w : Plant) (p : PosN) (o d i s : ℕ) (hd : d < 3) (hi : i < 2^(d+1)) :
    steps w p (2-d) (2^(d+1)*o+i) s = w.guardAt p o d i s := by
  let m := 2^(d+1)
  have he : (m*o+i)/m = o := by rw [Nat.mul_add_div (by positivity),Nat.div_eq_of_lt hi,Nat.add_zero]
  have hm : (m*o+i)%m = i := by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hi]
  unfold m at he hm
  unfold steps path Plant.guardAt Plant.start
  simp only [show 2-(2-d) = d by omega,he,hm,Option.map_map,Function.comp_def]

theorem map_match {α β : Type} {x y : Option α} {t : α → α} {l r : α → β}
    (hy : y = x.map t) (he : ∀ a, x = some a → r (t a) = l a) :
    y.map r = x.map l := by
  subst y
  cases x with
  | none => rfl
  | some a => exact congrArg some (he a rfl)
include S

theorem Sync.steps {k i s : ℕ} (hi : Small p k i) (hs : s ≤ lengthAt k)
    (hv : ¬ Hidden sd p k i) : Rename.steps w' p k i s = Rename.steps w p k i s := by
  have hk := hi.1
  have hc := (S.law.ready k i hi).seeds.resolve_right (fun h => hv h.2.2.1)
  have he := S.input (by omega) hi.2
  refine map_match he ?_
  rintro ⟨n,l,r⟩ ha
  rw [ha,Option.map_some] at he
  obtain ⟨j,hj,hj'⟩ := S.ticket hi ha
  generalize childMap e k i (n,l,r) = z at hj' he ⊢
  obtain ⟨m,a,b⟩ := z
  dsimp only at hj' ⊢
  exact (S.right.line hi he _ hs).trans ((congrArg (fun z => path g p k i z s) hj').trans
    ((along (q:=Rename.ticket h v p k i j) (r:=Rename.ticket g v p k i j) hs
      (S.law.ready k i hi).guards (hc j)).symm.trans
      ((congrArg (fun z => path h p k i z s) hj.symm).trans (S.left.line hi ha _ hs).symm)))

theorem Sync.view : FView sd p w w' := by
  refine ⟨S.upper,S.nonce,?_⟩
  intro o d i s ho hd hi hs he
  let m := 2^(d+1)
  have hm : (m*o+i)%m = i := by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hi]
  have hh : (m*o+i)/m = o := by rw [Nat.mul_add_div (by positivity),Nat.div_eq_of_lt hi,Nat.add_zero]
  have eq : 2-(2-d) = d := by omega
  have hj : Small p (2-d) (m*o+i) := by
    refine ⟨by omega,?_⟩
    rw [show K0-(2-d) = d+1+posULog p.val by omega,pow_add]
    exact (Nat.add_lt_add_left hi _).trans_le
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ho)
  rw [← steps_eq _ _ _ _ _ _ hd hi,← steps_eq w _ _ _ _ _ hd hi]
  apply S.steps hj (by rw [lengthAt,eq];exact hs)
  rw [Hidden,lengthAt,eq,show 2^(d+1) = m from rfl,hm,hh]
  exact fun hn => hn (CodeW.View.EdgeK.later hs he)

theorem Sync.mem (q : Query) : move e q ∈ logOf w' p ↔ q ∈ logOf w p := by
  rw [S.reads]; exact List.mem_map_of_injective (injective e)

theorem Sync.read (q : Query) (hf : move e q = q) (he : ans g q = ans h q) :
    w'.readAt T q = w.readAt T q := by
  have hh := S.mem q
  rw [hf] at hh
  change (if q ∈ logOf w' p then some (stream (w'.sr T) ((logOf w' p).idxOf q)) else none) =
    (if q ∈ logOf w p then some (stream (w.sr T) ((logOf w p).idxOf q)) else none)
  by_cases hm : q ∈ logOf w p
  · rw [if_pos (hh.mpr hm),if_pos hm,← S.left.read _ hm,← S.right.read _ (hh.mpr hm),he]
  · rw [if_neg (mt hh.mp hm),if_neg hm]

theorem Sync.offer (f : WotsLeaf) (l r : Node) :
    w'.readAt T (msgQ f l r) = w.readAt T (msgQ f l r) :=
  S.read _ (move_msg ..) (S.law.messages ..)

theorem Sync.top : topA w'.vals (w'.sr T) T = topA w.vals (w.sr T) T := by
  rw [PkG.top_values,PkG.top_values]
  dsimp only
  have hi : 3 ≤ posULog p.val+2 := by unfold posULog; omega
  rw [S.upper _ _ hi,S.upper _ _ hi]

omit S
variable {adv : Adversary Sizes69} {Q : ℕ} {b : Bounds adv Q} {hb : wide b}
  {x y : Pool (Base b)}

variable (A : Aligned (play hb x).w (play hb y).w sd u u') (H : Same hb x y)
include A

theorem Aligned.fts {d : PairedVerify.Item} (hd : d ∈ sd) : ftsOut (play hb y).w d = ftsOut (play hb x).w d := by
  obtain ⟨_,_,_,_,S⟩ := A (posFin d.pos)
  have hv := S.view
  have he := S.right.vals.trans S.left.vals.symm
  have ee : ∀ r j, edgeOut (play hb y).w d r j = edgeOut (play hb x).w d r j := by
    intro r j
    rw [edgeOut,edgeOut]
    dsimp only
    split
    · rename_i h
      have ho : d.owner 0 < posU (posFin d.pos).val := by
        change d.owner 0 < posU d.pos.nat
        rw [PkE.posU_nat]
        exact owner_lt_nOwners (U := d.pos.U) (by unfold HTPos.U; positivity) d.ch 0 (by decide)
      have hi : (d.c.leaf 0 / 2 ^ (roundL 0 - 1 - j) ^^^ 1) < 2^(j+1) := by
        have hl : d.c.leaf 0 < 16 := CodeW.View.leaf_lt d.c 0
        rw [pow_succ,Nat.mul_comm]
        apply S2795.Red.xor_one_lt
        have hj := h.2
        interval_cases j
        · change d.c.leaf 0 / 8 < 2*1;omega
        · change d.c.leaf 0 / 4 < 2*2;omega
        · change d.c.leaf 0 / 2 < 2*4;omega
      rw [hv.2.2 _ _ _ (cap 0 j - (d.c.digitsAt d.pos.U 0).getD j 0) ho h.2 hi (Nat.sub_le _ _) (Or.inl
        ⟨d.c,⟨d.pos,rfl,hd⟩,congrArg (fun U => CodeW.owner U d.ch 0) (PkE.posU_nat d.pos),
          .inr ⟨by rw [show roundL 0 - (j+1) = roundL 0 - 1 - j by omega],by
            change CodeW.capAt (posU d.pos.nat) (d.owner 0) 0 j - d.c.digitAt (posU d.pos.nat) 0 j ≤ _
            rw [PkE.posU_nat]
            exact le_rfl⟩⟩)]
    · rw [he]
  have ev : ∀ j i, ((play hb y).w.selected (.fts (posFin d.pos)) (j+3) i).map VT.val =
      ((play hb x).w.selected (.fts (posFin d.pos)) (j+3) i).map VT.val :=
    fun _ _ => hv.1 _ _ (by omega)
  simp only [ftsOut,ev,hv.2.1,he,funext fun r => funext (ee r)]

include H
theorem Aligned.msg (t : STree) (l : WotsLeaf) (a c : Node) :
    (play hb y).w.readAt t (msgQ l a c) = (play hb x).w.readAt t (msgQ l a c) := by
  cases t with
  | ht => rw [Plant.readAt,Plant.readAt,H.vals,H.ht]
  | fts p =>
    obtain ⟨_,_,_,_,S⟩ := A p
    exact S.offer l a c

theorem Aligned.words : (play hb x).words = (play hb y).words := by
  funext l
  have ht : topA (play hb y).w.vals ((play hb y).w.sr l.sub) l.sub = topA (play hb x).w.vals ((play hb x).w.sr l.sub) l.sub := by
    cases l.sub with
    | ht => rw [H.vals,H.ht]
    | fts p =>
      obtain ⟨_,_,_,_,S⟩ := A p
      exact S.top
  rw [Realization.Inputs.words,Realization.Inputs.words,wordsOf,wordsOf,PkG.word_read,PkG.word_read,ht]
  simp only [A.msg H]

end

/-! ## An opened eighth read is canonical and its endpoint is disclosed. -/

section
variable {e : Turns} {w w' : Plant} (S : Sync w w' p sd u u' v h g e)
local notation "F" => transport e h v p
theorem tip_call {d : NodeCall} (hd : d.Ok) (hk : d.k = 0)
    (hm : d.q ∈ logOf w p) : ∃ t : Tip, d = t.node w.vals := by
  have hh : ∀ {xs ys : List Query}, PkF.Keys w.vals w.vals xs ys → d.q ∈ xs → ∃ t : Tip, d = t.node w.vals := by
    intro xs ys hs
    induction hs with
    | nil => simp
    | cons h _ ih =>
      rw [List.mem_cons]
      rintro (he|hm)
      · cases h with
        | same hs => rw [← he] at hs; exact absurd hk (hs.2 _ (PkG.nodeFrame_q hd))
        | tip t => exact ⟨t,PkACD.nodeCall_inj hd (t.ok _) he⟩
      · exact ih hm
  exact hh (PkF.replay (v:=w.vals) (u:=w.vals) (fun _ _ _ _ => rfl) _ _).2.1 hm

variable {ds : List PairedVerify.Item} {sw : Words}
theorem see_tip {i : ℕ} (hi : i < 2^(K0-0)) (hd : ds ⊆ sd)
    (ho : LowOpen ds sw T 0 i) : ¬ Hidden sd p 0 i := by
  rw [Nat.sub_zero,pow_add,Nat.mul_comm] at hi
  have hl := ho (STree.eighth p i hi) (by rw [STree.inputs,dif_pos ⟨rfl,hi⟩])
  have hv := CodeW.View.edgeK_up (s := 8) (d := 2) (by decide)
    ((PkE.disclosed_edgeEnd ..).mp hl.1) ((PkE.disclosed_edgeEnd ..).mp hl.2)
  exact fun hn => hn (CodeW.View.EdgeK.mono (PkE.hist_mono (fun _ h => hd h) p.val) hv)

include S
theorem Sync.tip_raw {d : NodeCall} (hc : d.Ok) (ht : d.t = T) (hk : d.k = 0)
    (hm : d.q ∈ logOf w p) (hd : ds ⊆ sd) (ho : LowOpen ds sw T 0 d.i) :
    ans g d.q = ans h d.q := by
  obtain ⟨⟨a,i,n,hi,hn⟩,rfl⟩ := tip_call hc hk hm
  obtain rfl : a = p := STree.fts.inj ht
  have hj : i < 2^(posULog a.val+3-0) := hc.1.2
  have hv := see_tip hj hd ho
  have he := (S.law.ready 0 i ⟨by decide,hj⟩).seeds.resolve_right (fun h => hv h.2.2.1)
  have he' := (he ((⟨n,hn⟩,0),(0,0))).symm
  rw [S.left.vals]
  simp only [Rename.ticket,↓reduceIte,(below_ctx ..).lv,(below_ctx ..).ask _ (show 0 < posULog a.val+3 by omega)] at he'
  exact he'

end

/-! ## On a root read outside both products, neither child can have changed. -/

section
variable {e : Turns} {w w' : Plant} (S : Sync w w' p sd u u' v h g e)
local notation "F" => transport e h v p
variable {ds : List PairedVerify.Item} {sw : Words} {k i n : ℕ} {a b : Node}

def visit (w : Plant) (ds : List PairedVerify.Item) (sw : Words) (d : NodeCall) :=
  openRead w d.t d.q (¬ EarlyNode ds sw d w)

theorem unseen {d : NodeCall} (hn : d.q ∉ callsOf w.vals (w.sr d.t) d.t) :
    visit w ds sw d = none := by simp [visit,openRead,Plant.readAt,hn]

include S
theorem Sync.tip {d : NodeCall} (hc : d.Ok) (ht : d.t = T) (hk : d.k = 0)
    (hd : ds ⊆ sd) (sw : Words) : visit w' ds sw d = visit w ds sw d := by
  have hf : move e d.q = d.q := by rw [move_node e hc,nodeMove,if_pos hk]
  have hm := S.mem d.q
  rw [hf] at hm
  by_cases hr : d.q ∈ logOf w p
  · have hh := hm.mpr hr
    rw [logOf] at hr hh
    by_cases ho : LowOpen ds sw T 0 d.i
    · have he := S.read d.q hf (S.tip_raw hc ht hk hr hd ho)
      simp only [visit,openRead,EarlyNode,ht,hk,hr,hh,he]
    · simp [visit,openRead,EarlyNode,ht,hk,hr,hh,ho]
  · exact (unseen (d:=d) (by rw [ht];exact mt hm.mp hr)).trans
      (unseen (by rw [ht];exact hr)).symm

theorem Sync.frozen_child (hi : Small p 2 k) (hk : k/2 = i)
    (hm : Box h C ⟨T,3,i,0,a,b⟩ ∨ Box g C ⟨T,3,i,0,a,b⟩)
    (hu : ¬ u ((T).ask 3 i 0 a b)) (hu' : ¬ u' ((T).ask 3 i 0 a b)) :
    last e 2 k = Equiv.refl _ := by
  apply S.law.fixed _ _ hi
  refine (S.law.ready 2 k hi).seeds.resolve_right ?_
  intro hn
  have he := hn.2.2.2 rfl
  rw [hk] at he
  exact hm.elim (fun h => hu (he.1 _ _ h)) (fun h => hu' (he.2 _ _ h))

omit S in
theorem early_at {d : NodeCall} (ht : d.t = T) (hk : 3 ≤ d.k)
    (hm : d.q ∈ logOf w' p ↔ d.q ∈ logOf w p)
    (hh : w'.input T d.k d.i = w.input T d.k d.i) :
    EarlyNode ds sw d w' = EarlyNode ds sw d w := by
  rcases d with ⟨t,k,i,n,a,b⟩
  dsimp only at ht hk hh
  subst t
  unfold logOf at hm
  match k with
  | 0 | 1 | 2 => omega
  | 3 => simp only [EarlyNode,hm,hh]
  | _+4 => simp only [EarlyNode,hm]

omit S in
theorem visit_eq {d : NodeCall} (ht : d.t = T)
    (hh : EarlyNode ds sw d w' = EarlyNode ds sw d w)
    (he : w'.readAt T d.q = w.readAt T d.q) :
    visit w' ds sw d = visit w ds sw d := by
  simp only [visit,ht,hh]
  unfold openRead
  split
  · exact he
  · rfl

theorem Sync.children {k i : ℕ} (hi : (T).HasNode k i) (hz : k ≠ 0)
    (hl : last e (k-1) (2*i) = Equiv.refl _) (hr : last e (k-1) (2*i+1) = Equiv.refl _) :
    w'.input T k i = w.input T k i := by
  have hid : childMap e k i = id := by
    funext a
    simp [childMap,hz,hl,hr]
  exact (S.input hi.1 hi.2).trans (by rw [hid,Option.map_id,id_eq])

theorem Sync.branch {d : NodeCall} (hc : d.Ok) (ht : d.t = T) (hk : 3 ≤ d.k)
    (hl : last e (d.k-1) (2*d.i) = Equiv.refl _)
    (hr : last e (d.k-1) (2*d.i+1) = Equiv.refl _) (ds : List PairedVerify.Item) (sw : Words) :
    visit w' ds sw d = visit w ds sw d := by
  have hz : d.k ≠ 0 := by omega
  have hf : move e d.q = d.q := by
    rw [move_node e hc,nodeMove,if_neg hz,hl,hr]; rfl
  have hm := S.mem d.q
  have he := S.law.nodes d hc hk
  rw [hf] at hm he
  have hi := hc.1
  rw [ht] at hi
  exact visit_eq ht (early_at ht hk hm (S.children hi hz hl hr)) (S.read _ hf he)

theorem Sync.node {d : NodeCall} (hc : d.Ok) (ht : d.t = T) (hd : ds ⊆ sd)
    (hn : ¬ Upper.AuditLog.SharedAt w.vals d.q) (hu : ¬ u d.q) (hu' : ¬ u' d.q) (sw : Words) :
    visit w' ds sw d = visit w ds sw d := by
  rcases d with ⟨t,k,i,n,a,b⟩
  dsimp only at ht
  subst t
  match k with
  | 0 => exact S.tip hc rfl rfl hd sw
  | 1 => exact absurd (Upper.MatchBit.one hc rfl rfl _) hn
  | 2 => exact absurd (Upper.MatchBit.two hc rfl rfl _) hn
  | 3 =>
    obtain rfl : n = 0 := hc.2.2 rfl
    let d : NodeCall := ⟨T,3,i,0,a,b⟩
    by_cases hm : d.q ∈ logOf w p ∨ d.q ∈ logOf w' p
    · have hb : Box h C d ∨ Box g C d :=
        hm.imp (S.left.menu d hc (by exact Nat.zero_lt_succ _)) (S.right.menu d hc (by exact Nat.zero_lt_succ _))
      have hi := child_width (p:=p) (k:=3) (i:=i) (by decide) (by omega) hc.1.2
      exact S.branch hc rfl le_rfl
        (S.frozen_child ⟨by decide,Nat.lt_of_succ_lt hi⟩ (by change 2*i/2=i;omega) hb hu hu')
        (S.frozen_child ⟨by decide,hi⟩ (by change (2*i+1)/2=i;omega) hb hu hu') ds sw
    · exact (unseen (not_or.mp hm).2).trans (unseen (not_or.mp hm).1).symm
  | k+4 =>
    exact S.branch hc rfl (by change 3 ≤ k+4;omega)
      (S.law.high _ _ (by change 3 ≤ k+4-1;omega)) (S.law.high _ _ (by change 3 ≤ k+4-1;omega)) ds sw

end

/-! ## Compare every opening by its decoded frame. -/

section
variable {adv : Adversary Sizes69} {Q : ℕ} {b : Bounds adv Q} {hb : wide b}
  {x y : Pool (Base b)}
variable (A : Aligned (play hb x).w (play hb y).w sd u u') (H : Same hb x y)
include A H

theorem Aligned.node {d : NodeCall} (hc : d.Ok) {ds : List PairedVerify.Item} (hd : ds ⊆ sd)
    (hn : ¬ Upper.AuditLog.SharedAt (play hb x).w.vals d.q) (hu : ¬ u d.q) (hu' : ¬ u' d.q) (sw : Words) :
    visit (play hb y).w ds sw d = visit (play hb x).w ds sw d := by
  cases ht : d.t with
  | fts p =>
    obtain ⟨_,_,_,_,S⟩ := A p
    exact S.node hc ht hd hn hu hu' sw
  | ht => simp only [visit,openRead,Plant.readAt,EarlyNode,ht,H.vals,H.ht]

theorem Aligned.opens {ds : List PairedVerify.Item} (hd : ds ⊆ sd) (hu : ¬ u q) (hu' : ¬ u' q)
    (hn : ¬ Upper.AuditLog.SharedAt (play hb x).w.vals q) (sw : Words) :
    openAns (play hb y).w (play hb y).raw ds sw q =
      openAns (play hb x).w (play hb x).raw ds sw q := by
  unfold openAns
  split
  · have he (s : Site) : Examined (play hb x).w s = Examined (play hb y).w s := by
      cases s <;> simp only [Examined,H.vals,H.ht]
    rw [he,H.vals,H.av]
  split
  · rename_i d hd'
    obtain ⟨hc,rfl⟩ := decodeBy_spec hd'
    exact A.node H hc hd hn hu hu' sw
  split
  · unfold rootPair; rw [H.vals,H.top,H.rt]
  split
  · rename_i f j a b hf
    simp only [openRead,PkG.offer_lookup _ hf,parentCarry,H.vals,H.ht,A.msg H]
  split
  · rw [H.rt]
  split
  · rename_i g hg
    obtain ⟨_,rfl⟩ := decodeBy_spec hg
    have hn' : ¬ Upper.AuditLog.SharedAt (play hb y).w.vals g.q := H.vals ▸ hn
    simp only [openRead,Upper.MatchBit.no_guard hn,Upper.MatchBit.no_guard hn',ite_self]
  · rfl

end

end
end ShrincsGolfCandidate.S2769.Red.Gate38.Joint.Deal.Rename

namespace ShrincsGolfCandidate.S2769.Red.Gate38.Joint.Deal
open ShrincsGolf ShrincsGolfCandidate.S2769
open Realization (Bounds Base)
open Rename
variable {adv : Adversary Sizes69} {Q : ℕ} {b : Bounds adv Q}

/-- The first history suffices because every requested disclosure belongs
to both histories. The equality of openings holds for any common word table. -/
theorem search_of_links (hb : wide b) {x y : Pool (Base b)} {a c : Check}
    {u u' : Query → Prop} (he : x.1 = y.1) (hl : Links x y a.1 u u') :
    Search hb x y a c u u' := by
  have A := align hb he hl
  have H := same hb he
  refine ⟨A.words H,fun _ hd _ => (A.fts hd).symm,?_⟩
  intro ds hd _ q hu hu' hn sw _
  exact (A.opens H hd hu hu' (fun ⟨i,hi,hs⟩ => hn i hi hs) sw).symm

/-- Replay after changing the two private sides of a root. -/
theorem root_replay (hb : wide b) : ∀ j r, replay hb (atSlot j (asRoot r)) (half r.1) (half r.2)
    (Realization.address j 0 0) (Realization.HiddenRoot j r) :=
  fun _ _ _ _ hv _ _ ha _ => search_of_links hb (away hv).1 (root_link hv ha)

/-- Replay after changing the private quarters of one half. -/
theorem half_replay (hb : wide b) : ∀ j k, replay hb (atSlot j (asHalf k)) (quarter k.2.1) (quarter k.2.2)
    (Realization.address j 1 k.1.val) (Realization.HiddenHalf j k) :=
  fun _ _ _ _ hv _ _ ha _ => search_of_links hb (away hv).1 (half_link hv ha)

/-- Replay after changing the private eighths of one quarter. -/
theorem quarter_replay (hb : wide b) : ∀ j k, replay hb (atSlot j (asQuarterSite k)) eighth eighth
    (Realization.address j 2 k.val) (Realization.HiddenQuarter j k) :=
  fun _ _ _ _ hv _ _ ha _ => search_of_links hb (away hv).1 (quarter_link hv ha)

theorem replay_law (hb : wide b) : Replay hb := ⟨root_replay hb,half_replay hb,quarter_replay hb⟩

end ShrincsGolfCandidate.S2769.Red.Gate38.Joint.Deal
