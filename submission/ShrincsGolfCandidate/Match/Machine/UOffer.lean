-- Modified 2026-12-16 (Yukon, link Q2 = our P5 ported): two sign boot routines moved into unreachable holes; base Yukon link Q1 on Sikloon-btc PR 991 (b9c953c8), itself from PiHiker PR 984 and matejbester PR 974.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. The verifier retains the 53 instructions through the unrank return.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Update intermediate signer byte-size identities. Use the compact read-only data layout. Preserve the aggregate length of the two shared routines. Use the shortened NTT section size. Use the new symmetric table size. Reserve 42 words for the shared digit decoder before the unrank entry.
import ShrincsGolfCandidate.Match.Machine.SrTopBlk
import ShrincsGolfCandidate.Match.Machine.LeafMathSpecs
import ShrincsGolfCandidate.Match.SearchUP
import ShrincsGolfCandidate.Match.Machine.WotsDp
import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.S54F.Correct
import ShrincsGolfCandidate.Match.BudCode

/-!
# Offers of trees 0 to 2 and F (`u1_offers`, `u_offer`, `u_word`, `u_hit`)

* `offM`: `offP` (`SearchUP.lean`) on chosen nodes instead of indices. An accepted pair comes with the answer of its message call, because the program keeps the digits of that word.
* `tryM_offP`: `tryM` with the waiting pairs `ps` is `offP` on `ps`, then `tryM` with no pair waiting. An equation of computations: same result, same calls, same order.
* `OneSpec`: one offer. `U1Spec`: all partners of a new entry, from `ms_go` back to `m1_look` (word 48), to the twin check (word 69), or to `u_fail`.

Own cycles: 66 for each new entry, 58 for each offer, and `cWd` more for an answer that decodes (at most 14 in a search).
-/

namespace ShrincsGolfCandidate.S2769

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme (hQuery)

/-- `inl (some (p, a))`: `p` is accepted, with answer `a`. `inl none`: the search has failed. `inr (n, j)`: go on. -/
abbrev Off (α : Type) : Type := Option (α × BitVec 256) ⊕ (Nat × Nat)

def offM (c : Ctx) (A : Judge) (k : Nat) : List (VT × VT) → Nat → Nat → OracleComp HashSpec (Off (VT × VT))
  | [], n, j => pure (.inr (n, j))
  | p :: ps, n, j => do
    let a ← hQuery (c.ask k 0 0 p.1.val p.2.val)
    if A a then pure (.inl (some (p, a))) else if A.stop j a || n == 1 then pure (.inl none) else offM c A k ps (n - 1) (A.left j a)

variable {c : Ctx} {A : Judge} {rest : Nat → Half → OracleComp HashSpec (Option (VT × VT))} {b : Nat} {tl tr : Tr} {k : Nat}

theorem PSt.pick_val (st : PSt) (j : Nat) : (st.pick j).val = st.at' j := by cases st <;> rfl

/-- With a pair that waits, nothing is read. -/
theorem fillM_wait {nl nr : St → OracleComp HashSpec (Option VT × St)} {H : Half} (h : H.q ≠ []) (fuel : Nat) : fillM b nl nr fuel H = pure (true, H) := by
  have e : H.q.isEmpty = false := by simpa using h
  cases fuel <;> simp [fillM, e]

/-- `tryM` with pairs that wait. -/
theorem tryM_off (H : Half) : ∀ (q : List (VT × VT)) (n j : Nat), 1 ≤ n →
    tryM c A rest b tl tr k n j { H with q := q } = (offM c A k q n j >>= fun
      | .inl o => pure (o.map Prod.fst)
      | .inr (n, j) => tryM c A rest b tl tr k n j { H with q := [] })
  | [], n, j, _ => by simp [offM]
  | p :: q, n + 1, j, _ => by
    simp only [tryM, offM]
    rw [fillM_wait (by simp), pure_bind, bind_assoc]
    refine bind_congr fun a => ?_
    by_cases h1 : A a = true
    · simp [h1]
    · by_cases h2 : A.stop j a = true
      · simp [h1, h2]
      · cases n with
        | zero => simp [h1, h2, tryM]
        | succ n => simp only [h1, h2]; simpa using tryM_off H q (n + 1) (A.left j a) (by omega)

/-- Indices for chosen nodes. -/
theorem offM_offP (l r : PSt) : ∀ (ps : List (Nat × Nat)) (n j : Nat),
    offM c A k (ps.map fun p => (l.pick p.1, r.pick p.2)) n j = (offP c A k l r ps n j >>= fun
      | .inl o => pure (.inl (o.map fun x => ((l.pick x.1.1, r.pick x.1.2), x.2)))
      | .inr y => pure (.inr y))
  | [], n, j => by simp [offM, offP]
  | p :: ps, n, j => by
    simp only [List.map_cons, offM, offP, PSt.pick_val, bind_assoc]
    refine bind_congr fun a => ?_
    by_cases h1 : A a = true
    · simp [h1]
    · by_cases h2 : (A.stop j a || n == 1) = true
      · simp only [h1, h2]; simp
      · simp only [h1, h2]; simpa using offM_offP l r ps (n - 1) (A.left j a)

/-- **The offers of the program are those of `tryM`**: same result, same calls in the same order. -/
theorem tryM_offP (H : Half) (l r : PSt) (ps : List (Nat × Nat)) (n j : Nat) (hn : 1 ≤ n) (hq : H.q = ps.map fun p => (l.pick p.1, r.pick p.2)) :
    tryM c A rest b tl tr k n j H = (offP c A k l r ps n j >>= fun
      | .inl o => pure (o.map fun x => (l.pick x.1.1, r.pick x.1.2))
      | .inr (n, j) => tryM c A rest b tl tr k n j { H with q := [] }) := by
  have e : H = { H with q := ps.map fun p => (l.pick p.1, r.pick p.2) } := by rw [← hq]
  rw [e, tryM_off H _ n j hn, offM_offP, bind_assoc]
  refine bind_congr fun y => ?_
  rcases y with (_ | x) | y <;> simp

/-- `offP` on two lists. -/
theorem offP_append (c : Ctx) (A : Judge) (k : Nat) (l r : PSt) (qs : List (Nat × Nat)) : ∀ (ps : List (Nat × Nat)) (n j : Nat), offP c A k l r (ps ++ qs) n j = (offP c A k l r ps n j >>= fun
    | .inl o => pure (.inl o)
    | .inr (n, j) => offP c A k l r qs n j)
  | [], n, j => by simp [offP]
  | p :: ps, n, j => by
    simp only [List.cons_append, offP, bind_assoc]
    refine bind_congr fun a => ?_
    by_cases h1 : A a = true
    · simp [h1]
    · by_cases h2 : (A.stop j a || n == 1) = true
      · simp only [h1, h2]; simp
      · simp only [h1, h2]; simpa using offP_append c A k l r qs ps (n - 1) (A.left j a)

/-! ### One answer -/

/-- The three cases of an answer, as the program sees them. -/
theorem accU_none {ok : List Nat → Bool} {y cr : Nat} {a : BitVec 256} (h : decodeHWotsTarget y cr a = none) (j : Nat) :
    Scheme.accU ok y cr a = false ∧ (Scheme.accU ok y cr).stop j a = false ∧ (Scheme.accU ok y cr).left j a = j := by
  simp [Scheme.accU, Judge.stop, Judge.left, h]
theorem accU_some {ok : List Nat → Bool} {y cr : Nat} {a : BitVec 256} {ds : List Nat} (h : decodeHWotsTarget y cr a = some ds) (j : Nat) :
    Scheme.accU ok y cr a = ok ds ∧ (ok ds = false → (Scheme.accU ok y cr).stop j a = (j == 0) ∧ (Scheme.accU ok y cr).left j a = j - 1) := by
  refine ⟨by simp [Scheme.accU, h], fun e => ?_⟩
  simp [Scheme.accU, Judge.stop, Judge.left, h, e]

end ShrincsGolfCandidate.S2769

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine ShrincsGolfCandidate.S2769.Machine.Sr.Z

set_option maxRecDepth 8000

/-! ### Memory -/

abbrev UB : Nat := 0x4900
/-- Word `k` (a byte offset) of the block. -/
abbrev ub (s : MachineState) (k : Nat) : Word := s.getMem (BitVec.ofNat 64 (UB + k))

/-- The leaf above the tree: its layer, tree and leaf number, the carry, and the address of its metadata row. -/
structure Up where
  y : Nat
  tree : Nat
  lf : Nat
  cr : Nat
  m : Nat

structure UpOK (U : Up) : Prop where
  y : 0 ≤ U.y ∧ U.y < 4
  lf : U.lf < 4096
  cr : U.cr < 2 ^ 64
  m : U.m % 8 = 0 ∧ U.m + 128 ≤ 2 ^ 24

/-- What no offer changes: the fixed words of the message block, carry and metadata, and what `unrank_wots` reads. -/
structure UFix (U : Up) (s : MachineState) : Prop where
  hd : ub s 0 = BitVec.ofNat 64 (TAG_H_WOTS + U.y * 2 ^ 8 + U.lf * 2 ^ 12)
  tree : ub s 8 = BitVec.ofNat 64 U.tree
  z6 : ub s 48 = 0#64
  z7 : ub s 56 = 0#64
  cr : ub s 96 = BitVec.ofNat 64 U.cr
  m : ub s 104 = BitVec.ofNat 64 U.m
  mt : MetaAt s (BitVec.ofNat 64 U.m) U.y
  dp : DpInMem s (dpA U.y) (htW U.y) (htV U.y)

/-- Constants of the offers, set by `u_const`. `pt`: place of the partner's value, `UB + 16` or `UB + 32`. -/
structure OC (U : Up) (pt : Nat) (s : MachineState) : Prop where
  t0 : s.getReg .x5 = 0#64
  a0 : s.getReg .x10 = BitVec.ofNat 64 UB
  a1 : s.getReg .x11 = 64#64
  a2 : s.getReg .x12 = BitVec.ofNat 64 (UB + 64)
  a3 : s.getReg .x13 = BitVec.ofNat 64 (N_HTX U.y % 2 ^ 64)
  a4 : s.getReg .x14 = BitVec.ofNat 64 (N_HTX U.y / 2 ^ 64)
  a5 : s.getReg .x15 = BitVec.ofNat 64 (htBarrettM U.y)
  a6 : s.getReg .x16 = BitVec.ofNat 64 pt
  a7 : s.getReg .x17 = BitVec.ofNat 64 U.cr
  s1 : s.getReg .x9 = BitVec.ofNat 64 (K_HIT_144 * htCarryT U.y)
  s7 : s.getReg .x23 = BitVec.ofNat 64 (htCarryT U.y)
  s11 : s.getReg .x27 = BitVec.ofNat 64 UB

/-- The message call of the pair: `v` in the fixed place, `w` in the partner's place. -/
def msgQ (U : Up) (pt : Nat) (v w : Node) : Query := if pt = UB + 32 then wireHWots U.y U.tree U.lf 0 v w else wireHWots U.y U.tree U.lf 0 w v
/-- The place that the partner does not use. -/
def fixA (pt : Nat) : Nat := if pt = UB + 32 then UB + 16 else UB + 32

/-- Registers of an offer. Kept: s0, s2 to s9, s11 and sp, gp, tp; also s1 and s7 (same values again). -/
def offClob : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x26, .x28, .x29, .x30, .x31]
/-- Memory of an offer: partner's value, answer, refused words left, digits, frame word 136, stack of `unrank_wots`. -/
def offR (F pt : Nat) : List (Nat × Nat) := [(pt, pt + 16), (UB + 64, UB + 96), (UB + 120, UB + 128), (0x1260, 0x1310), (F - 48, F), (F + 136, F + 144)]

/-- Extra own cycles of an answer that decodes: the word and the test, then `u_const` if it is refused. -/
abbrev cW1 : Nat := 13800
/-- The same with `u_hit`. -/
abbrev cWd : Nat := 13900

/-! ### Statements -/

/-- **One offer**: `u_offer` at `uo`, return address in `ra`, partner's value `w` at `s5`. -/
def OneSpec (image : Image) (uo hit fail : Word) : Prop :=
  ∀ (s : MachineState) (U : Up) (F pt e n j : Nat) (v w : Node), s.pc = uo → UpOK U → UFix U s → OC U pt s → (pt = UB + 16 ∨ pt = UB + 32) → ub s 136 = BitVec.ofNat 64 pt →
    s.getReg .x2 = BitVec.ofNat 64 F → F % 8 = 0 → MS_TAB_END + 48 ≤ F → F + 144 ≤ U.m → s.getReg .x1 &&& ~~~1#64 = s.getReg .x1 →
    s.getReg .x21 = BitVec.ofNat 64 e → e % 8 = 0 → 0x110000 ≤ e → e + 24 ≤ MS_TAB_END → Val s e w → Val s (fixA pt) v →
    s.getReg .x26 = BitVec.ofNat 64 (n + 1) → n < 2 ^ 32 → ub s 120 = BitVec.ofNat 64 j → j < 2 ^ 32 →
    Amt image s (hQuery (msgQ U pt v w)) (48 + cW1) fun t a κ m => m = 1 ∧ RegsPreserved offClob s t ∧ MemEqOutside (offR F pt) s t ∧
      match decodeHWotsTarget U.y U.cr a with
      | none => κ ≤ 48 ∧ t.pc = s.getReg .x1 ∧ OC U pt t ∧ t.getReg .x26 = BitVec.ofNat 64 n ∧ ub t 120 = BitVec.ofNat 64 j
      | some ds => if skipOK U.y ds = true then t.pc = hit ∧ WDigs t ds (htL U.y) ∧ t.getReg .x26 = BitVec.ofNat 64 n ∧ Val t pt w
        else if j = 0 then t.pc = fail
        else t.pc = s.getReg .x1 ∧ OC U pt t ∧ t.getReg .x26 = BitVec.ofNat 64 n ∧ ub t 120 = BitVec.ofNat 64 (j - 1)

/-- Memory of all offers for one new entry: the block, digits, the waiting pair of the root, the two indices in the heap, frame word 136, stack of `unrank_wots`. -/
def u1R (T : Tab) : List (Nat × Nat) :=
  [(UB + 16, UB + 48), (UB + 64, UB + 96), (UB + 112, UB + 152), (0x1260, 0x1310), (Tab.sa 1 + 24, Tab.sa 1 + 32), (T.hp + 88, T.hp + 96), (T.hp + 120, T.hp + 128), (T.F - 48, T.F), (T.F + 136, T.F + 144)]

/-- The search between two rounds: `n` offers and `j` refused words left, first phase. -/
structure UAt (T : Tab) (U : Up) (n j : Nat) (s : MachineState) : Prop where
  fix : UFix U s
  n : ub s 112 = BitVec.ofNat 64 n
  j : ub s 120 = BitVec.ofNat 64 j
  w : ub s 144 = 0#64
  tb : s.getMem (BitVec.ofNat 64 (T.F + 104)) = BitVec.ofNat 64 T.tb

/-- What the offers need of the table besides `TabOK`: words 1 and 2 of row 0 are s5 and s7 of `ms_search`, read again after the offers. -/
structure TabU (T : Tab) : Prop where
  r1 : T.w 0 1 = BitVec.ofNat 64 T.R
  r2 : T.w 0 2 = if T.few then 127#64 else 0#64

/-- **All partners of a new entry**: `u1_offers` at `u1`, at the root with `h.q ≠ []`. -/
def U1Spec (image : Image) (b u1 fail : Word) : Prop :=
  ∀ (s : MachineState) (T : Tab) (U : Up) (c : Ctx) (β N k n j : Nat) (tl tr : Tr) (h : HalfP), s.pc = u1 → TabOK T → TabU T → TopE.Sits T (.join β N tl tr) 1 → UpOK U →
    MS_TAB_END + 48 ≤ T.F → T.F + 144 ≤ U.m → T.F + 144 ≤ T.tb → 0x5000 ≤ T.hp → (∀ v w, c.ask k 0 0 v w = wireHWots U.y U.tree U.lf 0 v w) →
    Env T s → AtJ T s 1 0 → HalfOK T β N tl tr 1 0 [] h s → h.q ≠ [] → UAt T U n j s → 1 ≤ n → n < 2 ^ 32 → j < 2 ^ 32 →
    Amt image s (offP c (accU (skipOK U.y) U.y U.cr) k h.l h.r h.q n j) (66 + 58 * h.q.length + cWd * (j + 1)) fun t r κ m =>
      RegsPreserved allClob s t ∧ MemEqOutside (u1R T) s t ∧ t.getReg .x2 = BitVec.ofNat 64 T.F ∧ m ≤ n ∧
      match r with
      | .inr (n', j') => t.pc = ad b 48 ∧ Env T t ∧ AtJ T t 1 0 ∧ HalfOK T β N tl tr 1 0 [] { h with q := [] } t ∧ UAt T U n' j' t ∧ 1 ≤ n' ∧ n' + m = n ∧ m = h.q.length ∧ j' ≤ j ∧
          κ ≤ 66 + 58 * m + cWd * (j - j')
      | .inl none => t.pc = fail ∧ κ ≤ 66 + 58 * m + cWd * (j + 1)
      | .inl (some (p, a)) => t.pc = ad b 69 ∧ Env T t ∧ p ∈ h.q ∧ LazyAt T t (.join β N tl tr) 1 0 (.join [] h.l h.r h.s h.q) ∧ ub t 144 = 1#64 ∧
          t.getMem (BitVec.ofNat 64 (T.F + 104)) = BitVec.ofNat 64 T.tb ∧ t.getReg .x9 = BitVec.ofNat 64 T.tb ∧
          t.getMem (BitVec.ofNat 64 (T.hp + 88)) = BitVec.ofNat 64 p.1 ∧ t.getMem (BitVec.ofNat 64 (T.hp + 120)) = BitVec.ofNat 64 p.2 ∧
          (∃ ds, decodeHWotsTarget U.y U.cr a = some ds ∧ skipOK U.y ds = true ∧ WDigs t ds (htL U.y)) ∧ κ ≤ 66 + 58 * m + cWd * (j + 1)

/-! ### Loop invariant -/

/-- At `uo_loop`: the pairs `q` are left, `n` offers and `j` refused words. `ps`: partners (`Chain 32` of node `3 - x`, as in `WaitAt`), `e`: the fixed entry, `x = 0`: it is a left one. -/
structure LoopU (T : Tab) (U : Up) (h : HalfP) (e : Nat) (ps : List Nat) (n j : Nat) (s : MachineState) : Prop where
  fix : UFix U s
  oc : OC U (if h.s % 2 = 1 then UB + 32 else UB + 16) s
  sp : s.getReg .x2 = BitVec.ofNat 64 T.F
  s8 : s.getReg .x24 = BitVec.ofNat 64 (Tab.sa 1)
  s9 : s.getReg .x25 + 24#64 = BitVec.ofNat 64 (T.eb (2 + h.s % 2))
  s0 : s.getReg .x8 = BitVec.ofNat 64 (hd1 ps)
  ch : Chain 32 s (T.eb (2 + h.s % 2)) ps
  fx : Val s (if h.s % 2 = 1 then UB + 16 else UB + 32) ((if h.s % 2 = 1 then h.l else h.r).at' e)
  i : ub s 128 = BitVec.ofNat 64 e
  pt : ub s 136 = BitVec.ofNat 64 (if h.s % 2 = 1 then UB + 32 else UB + 16)
  n1 : 1 ≤ n
  n : s.getReg .x26 = BitVec.ofNat 64 n
  j : ub s 120 = BitVec.ofNat 64 j
  w : ub s 144 = 0#64

/-- The pair of the fixed entry `e` and the partner `x`, as `WaitAt` has it. -/
def prU (st e x : Nat) : Nat × Nat := if st % 2 = 1 then (e, x) else (x, e)

/-- The query of an offer in the program is that of `offP`. -/
theorem msgQ_ask {U : Up} {c : Ctx} {k : Nat} (hc : ∀ v w, c.ask k 0 0 v w = wireHWots U.y U.tree U.lf 0 v w) (h : HalfP) (e x : Nat) :
    msgQ U (if h.s % 2 = 1 then UB + 32 else UB + 16) ((if h.s % 2 = 1 then h.l else h.r).at' e) ((if h.s % 2 = 1 then h.r else h.l).at' x) =
      c.ask k 0 0 (h.l.at' (prU h.s e x).1) (h.r.at' (prU h.s e x).2) := by
  unfold msgQ prU
  by_cases h1 : h.s % 2 = 1
  · simp [h1, hc]
  · simp [h1, hc]

end ShrincsGolfCandidate.S2769.Machine.Sr.UO

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Link

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2769.Scheme

/-- Link Q2 (our P5): the fifteen never-executed nops after `unrankCore` hold the sign boot row
routine (entries 0x1e94 and 0x1eb0; both `jal x3` calls reach the scan loop at 0x2414). -/
def bootRowHole : List (BitVec 32) := [
  0x00058413#32, 0x000016b7#32, 0x00d586b3#32, 0x00068593#32, 0x1bc00713#32, 0x00000793#32, 0x568001ef#32, 0x00058413#32,
  0xff840613#32, 0x00063783#32, 0x00048693#32, 0x00050713#32, 0x550001ef#32, 0x00068493#32, 0x00008067#32]

/-- Fill the 249 words between division and unranking with signer code.
Both calls in unrankCore jump back to the preceding decoder. -/
def wotsBody (pre mid post : List (BitVec 32)) :=
  pre ++ (CODE_divmod_128_64 ++ (mid ++ (halfCode ++ (unrankCore ++ (bootRowHole ++ post)))))

def wotsBase (pre : List (BitVec 32)) := mainEntry + BitVec.ofNat 64 (4 * pre.length)

private theorem leftCode {im : Image} {p : Word} {a b : List (BitVec 32)}
    (h : CodeAt im p (a ++ b)) : CodeAt im p a := by
  have hc := CodeAt.sub h 0 a.length (by simp)
  simpa only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero, List.drop_zero, List.take_left] using hc

private theorem rightCode {im : Image} {p : Word} {a b : List (BitVec 32)}
    (h : CodeAt im p (a ++ b)) : CodeAt im (p + BitVec.ofNat 64 (4 * a.length)) b := by
  have hc := CodeAt.sub h a.length b.length (by simp)
  rwa [List.drop_left, List.take_length] at hc

variable (pre mid post : List (BitVec 32)) (extra : List Byte)

theorem wots_length (hm : mid.length = 207) :
    (wotsBody pre mid post).length = pre.length + 335 + post.length := by
  simp only [wotsBody, List.length_append, hm, show CODE_divmod_128_64.length = 18 by rfl,
    show unrankCore.length = 53 by rfl, show bootRowHole.length = 15 by rfl,
    show halfCode.length = 42 by rfl]
  omega

theorem wots_byteSize (hm : mid.length = 207) :
    (convertImage (wotsBody pre mid post) extra).byteSize =
      129840 + 4 * (pre.length + post.length) + extra.length := by
  rw [convert_byteSize, wots_length pre mid post hm]
  omega

theorem wots_code (hm : mid.length = 207) (hb : pre.length + 335 + post.length < 2 ^ 32) :
    WotsAt (convertImage (wotsBody pre mid post) extra) (wotsBase pre) := by
  have hc := main_code (wotsBody pre mid post) extra (by rw [wots_length pre mid post hm]; exact hb)
  have div := rightCode (a := pre) hc
  have half := rightCode (a := mid) (rightCode (a := CODE_divmod_128_64) div)
  rw [hm, BitVec.add_assoc] at half
  have un := rightCode (a := halfCode) half
  rw [BitVec.add_assoc] at un
  refine ⟨leftCode div, ?_, leftCode half⟩
  exact (leftCode un : CodeAt (convertImage (wotsBody pre mid post) extra)
      (wotsBase pre + WOTS_unrank_wots) unrankCore)

/-- Link Q2 (our P5): the boot row routine follows `unrankCore`. -/
theorem wots_row (hm : mid.length = 207) (hb : (wotsBody pre mid post).length < 2 ^ 32) :
    CodeAt (convertImage (wotsBody pre mid post) extra)
      (wotsBase pre + WOTS_unrank_wots + 212#64) bootRowHole := by
  have hc := main_code (wotsBody pre mid post) extra hb
  have div := rightCode (a := pre) hc
  have half := rightCode (a := mid) (rightCode (a := CODE_divmod_128_64) div)
  rw [hm, BitVec.add_assoc] at half
  have un := rightCode (a := halfCode) half
  rw [BitVec.add_assoc] at un
  have full : CodeAt (convertImage (wotsBody pre mid post) extra)
      (wotsBase pre + WOTS_unrank_wots) (unrankCore ++ (bootRowHole ++ post)) := un
  have r := leftCode (rightCode (a := unrankCore) full)
  rwa [show 4 * unrankCore.length = 212 from rfl] at r

/-- Use the inter-routine gap for the shared T3 fallback. The scan falls
through to resume. The two branches out of the root matcher land on the
first two words of exits. Both continuations belong to the caller. -/
def fallbackMid (resume exits : List (BitVec 32)) :=
  Sr.CODE_sort ++ (Sr.Packed.batchUsableCode ++ (resume ++ (Sr.Packed.batchMatchCode ++ exits)))

def fallbackSort (pre : List (BitVec 32)) := wotsBase pre + 72#64
def fallbackScan (pre : List (BitVec 32)) := fallbackSort pre + 288#64
def fallbackRoot (pre resume : List (BitVec 32)) :=
  fallbackScan pre + 60#64 + BitVec.ofNat 64 (4*resume.length)

variable (resume exits : List (BitVec 32))

theorem fallback_length (space : resume.length + exits.length = 53) :
    (fallbackMid resume exits).length = 207 := by
  simp only [fallbackMid,List.length_append,show Sr.CODE_sort.length = 72 from rfl,
    show Sr.Packed.batchUsableCode.length = 15 from rfl,
    show Sr.Packed.batchMatchCode.length = 67 from rfl]
  omega

theorem fallback_code (space : resume.length + exits.length = 53)
    (hb : pre.length + 335 + post.length < 2 ^ 32) :
    let image := convertImage (wotsBody pre (fallbackMid resume exits) post) extra
    CodeAt image (fallbackSort pre) Sr.CODE_sort ∧
    CodeAt image (fallbackScan pre) Sr.Packed.batchUsableCode ∧
    CodeAt image (fallbackScan pre + 60#64) resume ∧
    CodeAt image (fallbackRoot pre resume) Sr.Packed.batchMatchCode ∧
    CodeAt image (fallbackRoot pre resume + 268#64) exits ∧ WotsAt image (wotsBase pre) := by
  have hm := fallback_length resume exits space
  have hc := main_code (wotsBody pre (fallbackMid resume exits) post) extra
    (by rw [wots_length pre _ post hm]; exact hb)
  have mid := leftCode (a := fallbackMid resume exits)
    (rightCode (a := CODE_divmod_128_64) (rightCode (a := pre) hc))
  have scan := rightCode (a := Sr.CODE_sort) mid
  have rest := rightCode (a := Sr.Packed.batchUsableCode) scan
  have root := rightCode (a := resume) rest
  exact ⟨leftCode mid,leftCode scan,leftCode rest,leftCode root,
    rightCode (a := Sr.Packed.batchMatchCode) root,wots_code pre _ post extra hm hb⟩

theorem fallback_byteSize (space : resume.length + exits.length = 53) :
    (convertImage (wotsBody pre (fallbackMid resume exits) post) extra).byteSize =
      129840 + 4*(pre.length+post.length) + extra.length :=
  wots_byteSize pre _ post extra (fallback_length resume exits space)

theorem fallback_valid (space : resume.length + exits.length = 53)
    (he : extra.length ≤ 63776) (ha : extra.length % 16 = 0)
    (hb : 129840 + 4*(pre.length+post.length) + extra.length < MAX_PROGRAM_BYTES) :
    (convertImage (wotsBody pre (fallbackMid resume exits) post) extra).Valid ⟨2754⟩ layout69 := by
  apply convert_valid _ _ he ha
  rw [wots_length pre _ post (fallback_length resume exits space)]
  omega

private theorem loaded_suffix {s : MachineState} {data tail : List Byte} {base addr n : Nat}
    (h : DataAt data base s) (ha : base + n = addr) (hn : n % 8 = 0)
    (ht : data.drop n = tail) : DataAt tail addr s := by
  subst tail addr
  intro i hi
  rw [List.length_drop] at hi
  have hw := h (n/8 + i) (by omega)
  rw [show 8 * (n/8 + i) = n + 8*i by omega, ← Nat.add_assoc, ← List.drop_drop] at hw
  exact hw

/-- The signer has the same immutable metadata and rank tables as the verifier. -/
theorem loaded_ro (body : List (BitVec 32)) (he : extra.length ≤ 63776) (ha : extra.length % 16 = 0)
    {s : MachineState} (h : DataAt (convertImage body extra).data (dataBase (convertImage body extra)) s) :
    RodataAt s := by
  obtain ⟨_, _, _, addr, suffix⟩ := linked (conversions body) extra he ha
  change dataBase (convertImage body extra) + 74624 + extra.length = RO_SEARCH_F at addr
  change (convertImage body extra).data.drop (74624 + extra.length) = _ at suffix
  apply loaded_suffix (n := (74624 + extra.length) + (1728 + 32)) h
  · unfold RO_SEARCH_F RO_OFFERS RO_FOLD_ODD at addr
    unfold RO_FOLD_ODD
    omega
  · omega
  · rw [← List.drop_drop, suffix, ← fTables_length, ← show offerBytes.length = 32 from rfl]
    change (fTables ++ (offerBytes ++ verifyData)).drop _ = verifyData
    rw [← List.append_assoc, ← List.length_append, List.drop_left]

/-- The signer reads these constants before division and after a rejected word. -/
structure OfferMeta (s : MachineState) (l : Fin 4) : Prop where
  len : s.getMem (wotsMetaAddress l + 24#64) = BitVec.ofNat 64 (htL l)
  width : s.getMem (wotsMetaAddress l + 32#64) = BitVec.ofNat 64 (htW l)
  carry : s.getMem (wotsMetaAddress l + 48#64) = BitVec.ofNat 64 (htCarryT l)
  limit : s.getMem (wotsMetaAddress l + 64#64) = BitVec.ofNat 64 (K_HIT_144 * htCarryT l)
  low : s.getMem (wotsMetaAddress l + 72#64) = BitVec.ofNat 64 (N_HTX l % 2 ^ 64)
  high : s.getMem (wotsMetaAddress l + 80#64) = BitVec.ofNat 64 (N_HTX l / 2 ^ 64)
  barrett : s.getMem (wotsMetaAddress l + 88#64) = BitVec.ofNat 64 (htBarrettM l)

private def offerRow := (dataSections.getD 18 (0, [])).2
private def offerField (l : Fin 4) (j : Nat) :=
  bytesToWordLE ((offerRow.drop (8 * (16 * l.val + j))).take 8)

set_option maxRecDepth 4096 in
private theorem offer_fields (l : Fin 4) :
    offerField l 4 = BitVec.ofNat 64 (htW l) ∧ offerField l 6 = BitVec.ofNat 64 (htCarryT l) ∧
    offerField l 8 = BitVec.ofNat 64 (K_HIT_144 * htCarryT l) ∧
    offerField l 9 = BitVec.ofNat 64 (N_HTX l % 2 ^ 64) ∧
    offerField l 10 = BitVec.ofNat 64 (N_HTX l / 2 ^ 64) ∧
    offerField l 11 = BitVec.ofNat 64 (htBarrettM l) := by
  fin_cases l <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 4096 in
theorem offer_meta {s : MachineState} (h : RodataAt s) (l : Fin 4) : OfferMeta s l := by
  have sectionAt : (RO_META, offerRow) ∈ dataSections :=
    List.mem_of_getElem? (l := dataSections) (i := 18) rfl
  have field (j : Nat) (hj : j < 16) :
      s.getMem (wotsMetaAddress l + BitVec.ofNat 64 (8 * j)) = offerField l j := by
    have := l.isLt
    have step := h.section sectionAt (16 * l.val + j) (by rw [show offerRow.length = 1424 by rfl]; omega)
    rw [wotsMetaAddress, bv_ofNat_add,
      show RO_META + 128 * l.val + 8 * j = RO_META + 8 * (16 * l.val + j) by omega]
    exact step
  obtain ⟨w, c, lim, lo, hi, b⟩ := offer_fields l
  exact ⟨(h.wotsMeta l).length, (field 4 (by decide)).trans w, (field 6 (by decide)).trans c,
    (field 8 (by decide)).trans lim, (field 9 (by decide)).trans lo,
    (field 10 (by decide)).trans hi, (field 11 (by decide)).trans b⟩

theorem ro_frame {s t : MachineState} {rs : List (Nat × Nat)} (h : RodataAt s)
    (mem : MemEqOutside rs s t) (below : ∀ r ∈ rs, r.2 ≤ RO_FOLD_ODD) : RodataAt t := by
  intro i hi
  rw [mem _ (fun r hr => Or.inr ((below r hr).trans ?_)), h i hi]
  rw [verifyData_length] at hi
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold RO_FOLD_ODD; omega)]
  omega

theorem sign_unrank (hm : mid.length = 207) (hb : pre.length + 335 + post.length < 2 ^ 32)
    (s : MachineState) (hpc : s.pc = wotsBase pre + WOTS_unrank_wots) (l : Fin 4) (rk : Nat)
    (hrk : rk < N_HTX l) (hro : RodataAt s) (hlo : (s.getReg .x2).toNat ≤ RO_FOLD_ODD)
    (hsp : StackOK s 48) (ha0 : s.getReg .x10 = wotsMetaAddress l)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 rk) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) :
    ∃ t k cyc, k ≤ 13000 ∧ cyc ≤ 13500 ∧ Steps (convertImage (wotsBody pre mid post) extra) s k cyc t ∧
      Ret s t callerClob [(0x1260, 0x1260 + 8 * htL l), stk s 48] ∧ WDigs t (unrankWots l rk) (htL l) ∧
      RodataAt t := by
  have H : (wotsMetaAddress l).toNat % 8 = 0 ∧ RO_FOLD_ODD ≤ (wotsMetaAddress l).toNat ∧
      (wotsMetaAddress l).toNat + 128 ≤ MEMORY_BYTES := by fin_cases l <;> decide
  obtain ⟨t, k, cyc, hk, hc, run, ret, dig⟩ := unrankWots_spec (wots_code pre mid post extra hm hb) s hpc l.val rk _ l.isLt hrk
    (hro.wotsMeta l) H.1 (hlo.trans H.2.1) H.2.2 hlo (hro.wotsTables l) hsp ha0 ha1 ha2

  refine ⟨t, k, cyc, hk, hc, run, ret, dig, ro_frame hro ret.2.2 ?_⟩
  have hlen : htL l ≤ 22 := by fin_cases l <;> decide
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, stk]
  exact ⟨by unfold RO_FOLD_ODD; omega, hlo⟩

end ShrincsGolfCandidate.S2769.Machine.Survive.Link

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Link

private theorem prefix_bit (r : S54F.Row) (c p d : Nat) :
    (foldPrefixMask r c d).testBit p = true ↔ ∃ j < d, r.schedule c j = p := by
  induction d with
  | zero => simp [foldPrefixMask]
  | succ d ih =>
    rw [foldPrefixMask, Nat.testBit_or, Bool.or_eq_true, ih, Nat.one_shiftLeft,
      Nat.testBit_two_pow, decide_eq_true_eq]
    exact ⟨fun h => h.elim (fun ⟨j,hj,e⟩ => ⟨j,by omega,e⟩) (fun e => ⟨d,by omega,e⟩),
      fun ⟨j,hj,e⟩ => if h : j < d then Or.inl ⟨j,h,e⟩ else Or.inr (by rwa [← show j = d by omega])⟩

/-- Accumulator for the nine halfword masks of the absorbing chains. -/
def offerMask (r : S54F.Row) (ds : List Nat) (n : Nat) : Nat :=
  (List.range n).foldl (fun acc i =>
    acc ||| foldPrefixMask r (r.plain+i) (ds.getD (r.plain+i) 0)) 0

theorem offerMask_bit (r : S54F.Row) (ds : List Nat) (n p : Nat) :
    (offerMask r ds n).testBit p = true ↔
      ∃ c < r.plain+n, r.plain ≤ c ∧ ∃ j < ds.getD c 0, r.schedule c j = p := by
  induction n with
  | zero => simp [offerMask]; omega
  | succ n ih =>
    have step : offerMask r ds (n+1) = offerMask r ds n |||
        foldPrefixMask r (r.plain+n) (ds.getD (r.plain+n) 0) := by
      rw [offerMask, List.range_succ, List.foldl_append]; rfl
    rw [step, Nat.testBit_or, Bool.or_eq_true, ih, prefix_bit]
    constructor
    · rintro (⟨c,hc,lo,e⟩|e)
      · exact ⟨c,by omega,lo,e⟩
      · exact ⟨_,by omega,by omega,e⟩
    · rintro ⟨c,hc,lo,e⟩
      by_cases h : c < r.plain+n
      · exact Or.inl ⟨c,h,lo,e⟩
      · exact Or.inr (by rwa [← show c = r.plain+n by omega])

theorem offerMask_covers (r : S54F.Row) (ds : List Nat)
    (valid : r.Valid (fun c => ds.getD c 0)) :
    offerMask r ds 9 = 2^(r.m+3)-1 ↔ r.Covers (fun c => ds.getD c 0) := by
  rw [S54F.Row.covers_iff valid]
  constructor
  · intro eq p hp
    apply (offerMask_bit r ds 9 p).mp
    rw [eq, Nat.testBit_two_pow_sub_one, decide_eq_true hp]
  · intro cov
    apply Nat.eq_of_testBit_eq
    intro p
    rw [Nat.testBit_two_pow_sub_one]
    by_cases h : p < r.m+3
    · rw [decide_eq_true h]
      exact (offerMask_bit r ds 9 p).mpr (cov p h)
    · rw [decide_eq_false h, Bool.eq_false_iff]
      intro bit
      obtain ⟨c,_,lo,j,_,e⟩ := (offerMask_bit r ds 9 p).mp bit
      exact h (e ▸ (r.earlier lo j).1)

/-- The signer tests coverage directly on every successfully decoded rank. -/
theorem offerMask_skip (l : Fin 4) (rk : Nat) (hrk : rk < N_HTX l) :
    offerMask (S54F.package91 l) (unrankWots l rk) 9 = 2^((S54F.package91 l).m+3)-1 ↔
      skipOK l (unrankWots l rk) = true := by
  rw [skipOK_iff]
  exact offerMask_covers _ _ ((wotsOK_iff l _).mp (Bud.unrankWots_ok l.isLt hrk)).2

end ShrincsGolfCandidate.S2769.Machine.Survive.Link
