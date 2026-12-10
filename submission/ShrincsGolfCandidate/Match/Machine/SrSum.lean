import ShrincsGolfCandidate.Match.Machine.SrWalkTop
import ShrincsGolfCandidate.Match.Machine.SrTopTree
import ShrincsGolfCandidate.Match.Machine.SrTabs

/-!
# Tree search: the own cycles of all parts stay within `msCyc` (`SrSum.lean`)

`msSum scan k t`: every part of `ms_search` on table `k`, all in the worst case at once.
* entry with both clearing loops (`cIn`), lazy phase once (`126`) and 206 for each entry, second phase (`wAll 206`, which pays for the lazy entries too);
* twin check `twC` of all nodes with full lists, `ms_pick` (74 for each nonce node), and `frC t` for `m2_root` (one round of 43 for each usable entry of node 2), the moves at the root
  and the return.

`sum_ok`: `msSum scan k t + left k ≤ msCyc k` for the seven tables. `lazy_le`: the entries of the lazy phase alone also fit in `wAll 206`. `calls_ok`: the calls.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Wk

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769.Scheme

set_option maxRecDepth 8000

/-- `entryS`: 29 instructions, `ms_zstate` (3 for each of 12,288 words), `ms_ztab` (10 for each of 132,800 blocks). -/
abbrev cIn : Nat := 1364893

/-- The twin check does not depend on addresses. -/
def twN (scan : Bool) (k : Nat) : Nat := Top.twC scan (msT k 0 0 0 0 fun _ => (0, 0)) (2 * tip0 k - 2) 2
theorem twC_eq (scan : Bool) (k F tb hp : Nat) (x2 : Word) (inp : Nat → Node × Node) : Top.twC scan (msT k F tb hp x2 inp) (2 * tip0 k - 2) 2 = twN scan k := by
  have : ∀ N i, Top.twC scan (msT k F tb hp x2 inp) N i = Top.twC scan (msT k 0 0 0 0 fun _ => (0, 0)) N i := fun N => by
    induction N with
    | zero => exact fun _ => rfl
    | succ N ih => intro i; rw [Top.twC, Top.twC, ih]; rfl
  exact this _ _

def msSum (scan : Bool) (k : Nat) (t : Tr) : Nat := cIn + 126 + wAll 206 scan t + twN scan k + 74 * tip0 k + frC t

/-- The tree of table `k`. -/
def tabTr (k : Nat) : Tr := if k < 4 then htShape k else ftsShape k
/-- Room that is left. -/
def left : Nat → Nat | 0 => 4000000 | 1 => 4000000 | 2 => 4000000 | 3 => 3000000 | 4 => 4000000 | 5 => 4000000 | _ => 4000000
theorem left_ge (k : Nat) : 4 ≤ left k := by unfold left; split <;> decide

theorem sum_tab : ∀ k < 7, msSum false k (tabTr k) + left k ≤ msCyc k := by decide +kernel

theorem case_tab {c : Ctx} {t : Tr} {H k w : Nat} (h : MsCase c t H k w) : k < 7 ∧ t = tabTr k := by
  cases h with
  | ht l _ _ hl _ => exact ⟨by omega, by rw [tabTr, if_pos hl]⟩
  | fts _ _ u h4 h6 _ => exact ⟨by omega, by rw [tabTr, if_neg (by omega)]⟩

theorem sum_scan : msSum true 3 (tabTr 3) + left 3 ≤ msCycles true 3 := by decide +kernel

/-- **All parts of one search, on its real table**, in the form of SrTop. `wAll_eq` splits `wAll`. -/
theorem sum_ok {scan : Bool} {c : Ctx} {t : Tr} {H k w : Nat} (h : MsCase c t H k w) (F tb hp : Nat) (x2 : Word) (inp : Nat → Node × Node) (hk3 : scan = true → k = 3) :
    1364893 + 126 + wAll 206 scan t + Top.twC scan (msT k F tb hp x2 inp) (2 * (msT k F tb hp x2 inp).tip0 - 2) 2 + 74 * (msT k F tb hp x2 inp).tip0 + frC t + left k ≤ msCycles scan k := by
  obtain ⟨hk, rfl⟩ := case_tab h
  have hsum : msSum scan k (tabTr k) + left k ≤ msCycles scan k := by
    cases scan
    · exact sum_tab k hk
    · obtain rfl := hk3 rfl
      exact sum_scan
  rwa [msSum, ← twC_eq scan k F tb hp x2 inp] at hsum

/-- The lazy phase alone: its entries are paid by the second phase that does not run. -/
theorem lazy_le {scan : Bool} {T : Tab} {c : Ctx} {t : Tr} {st : PSt} {i k x : Nat} (f : Fits T c t i k x) (e : Even t st) : 206 * tot st ≤ wT 206 scan T t i := by
  obtain ⟨a1, a2, -⟩ := cr_le scan f e
  have := tot_hs e
  simp only [cr, wT, cEnt, cHlf] at a2 ⊢
  omega

/-- **Calls**: lazy phase, and lazy phase with second phase. -/
theorem calls_ok {T : Tab} {c : Ctx} {β n k x m1 m2 : Nat} {tl tr : Tr} {l r : PSt} (f : Fits T c (.join β n tl tr) 1 k x) (el : Even tl l) (er : Even tr r) :
    tot l + tot r ≤ (Tr.join β n tl tr).hard ∧ (m1 + tot l ≤ tl.hardAt → m2 + tot r ≤ tr.hardAt → tot l + tot r + (m1 + m2) ≤ (Tr.join β n tl tr).hard) := by
  obtain ⟨-, -, -, -, -, f6, f7⟩ := f
  have a := (cr_le false f6 el).2.2
  have b := (cr_le false f7 er).2.2
  simp only [Tr.hard]
  omega

end ShrincsGolfCandidate.S2769.Machine.Sr.Wk
