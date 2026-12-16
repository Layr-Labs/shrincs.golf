-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWHighBroad

/-! Split a large first-moment check by the size of the parent group.
Each band covers every possible owner count, including zero. -/
namespace Pair54.Row.Live.High.Cache.Slice
open Flow Pack
open ShrincsGolfCandidate.J9.Stride91.Price.Grid (upper)
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

elab "headState " id:ident q:num book:num r:num : command => do
  let v := suggestHead q.getNat book.getNat
  Split.proofTable id.getId (if r.getNat == 0 then proposeHead q.getNat 0 v else v)

noncomputable section

def band (u v : V) (l r : ℕ) :=
  scan (r-l) fun d => force (Nat.add l d) fun m =>
    scan (Nat.add m 1) fun a => force (Nat.sub m a) fun b => Nat.beq (u a b) (v a b)

def Agrees (u v : V) (l r : ℕ) :=
  ∀ a b, l ≤ a+b → a+b < r → u a b = v a b

variable {q d i U n l r k : ℕ} {u v : V} {tab head topTab : Rows}
theorem agree (h : band u v l r = true) : Agrees u v l r := by
  intro a b lo hi
  unfold band at h
  have row := scanned h (show a+b-l < r-l by omega)
  simp only [Radix.force_eq,Nat.add_eq,Nat.sub_eq,Nat.add_sub_of_le lo] at row
  have eq := scanned (m := a+b+1) row (show a < a+b+1 by omega)
  simp only [Nat.beq_eq,Nat.add_sub_cancel_left] at eq
  exact eq

theorem Agrees.join (a : Agrees u v l k) (b : Agrees u v k r) : Agrees u v l r := by
  intro i j lo hi
  by_cases cut : i+j < k
  · exact a i j lo cut
  · exact b i j (by omega) hi

theorem Agrees.apply {L : ℕ} {f : Up.Table} (h : Agrees u v 0 (q+1))
    (base : FitsAt q L u f) : FitsAt q L v f := by
  intro a b e hi
  rw [← h a b (by omega) (by omega)]
  exact base a b e hi

def rootAt (tab : Rows) : V := fun a b =>
  force (Nat.add a b) fun m => entry tab m (cond (Nat.ble m 18) a 0)

/-- Each head uses a separate checkpoint. -/
theorem checkpoint (good : Middle q 12 tab) (z : Bool)
    (first : Agrees (Pack.step q 1 (grid U 1 z) (readAt tab)) (broadAt head) 0 (q+1))
    (last : Agrees (Pack.step q 0 start1 (broadAt head)) (rootAt topTab) 0 (q+1)) :
    price U q 1 z = launch q (weights U) (rootAt topTab) := by
  have bd : bounded 1 (grid U 1 z) = true := by
    unfold grid
    split
    · cases z
      exacts [bound_raw1,bound_syn1]
    · exact bound_broad1
  have b := first.apply (step_ok (by decide : (1 : Fin 15).val ≤ 2) bd (by decide : 12 < 14) good)
  have f := last.apply (step_ok (by decide : (0 : Fin 15).val ≤ 2) bound_start1 (by decide : 13 < 14) b)
  have hw : weights U 0+weights U 1+weights U 2+weights U 3 = 64 := by
    unfold weights; split_ifs <;> decide
  exact (start_ok f _ hw (show 0+0+0+q ≤ q by omega)).read.symm

/-- Once m exceeds twelve, all three first-round books drop the
local test. Share the free draws and compare just the stored outputs. -/
theorem reuse {t t' : Rows} {f : V}
    (a : Agrees (Pack.step q 1 t f) u 0 r) (sameTail : Agrees u v 13 r)
    (b : Agrees (Pack.step q 1 t' f) v 0 13) :
    Agrees (Pack.step q 1 t' f) v 0 r := by
  intro i j lo hi
  by_cases small : i+j < 13
  · exact b i j lo small
  have off : Nat.ble (i+j) (Local.cutoff 1) = false := by
    change Nat.ble (i+j) 12 = false
    cases e : Nat.ble (i+j) 12
    · rfl
    rw [Nat.ble_eq] at e
    omega
  rw [← sameTail i j (by omega) hi,← a i j lo hi]
  simp only [Pack.step,Radix.force_eq,Nat.add_eq,off,cond_false]


midState state2at52 52 2
theorem depth2at52 : Middle 52 2 state2at52 := initial (by decide) (by decide +kernel)
midState state4at52 52 4
theorem depth4at52 : Middle 52 4 state4at52 := nextState (n := 2) depth2at52 (by decide) (by decide +kernel)
midState state6at52 52 6
theorem depth6at52 : Middle 52 6 state6at52 := nextState (n := 2) depth4at52 (by decide) (by decide +kernel)
midState state8at52 52 8
theorem depth8at52 : Middle 52 8 state8at52 := nextState (n := 2) depth6at52 (by decide) (by decide +kernel)
midState state10at52 52 10
theorem depth10at52 : Middle 52 10 state10at52 := nextState (n := 2) depth8at52 (by decide) (by decide +kernel)
midState state12at52 52 12
theorem depth12at52 : Middle 52 12 state12at52 := nextState (n := 2) depth10at52 (by decide) (by decide +kernel)

headState nh 52 1 1
headState nr 52 1 0
headState sh 52 2 1
headState sr 52 2 0
headState wh 52 3 1
headState wr 52 3 0

theorem n1b0 : Agrees (Pack.step 52 1 (grid 16 1 false) (readAt state12at52)) (broadAt nh) 0 19 :=
  agree (by decide +kernel)
theorem n1b19 : Agrees (Pack.step 52 1 (grid 16 1 false) (readAt state12at52)) (broadAt nh) 19 29 :=
  agree (by decide +kernel)
theorem n1b29 : Agrees (Pack.step 52 1 (grid 16 1 false) (readAt state12at52)) (broadAt nh) 29 36 :=
  agree (by decide +kernel)
theorem n1b36 : Agrees (Pack.step 52 1 (grid 16 1 false) (readAt state12at52)) (broadAt nh) 36 42 :=
  agree (by decide +kernel)
theorem n1b42 : Agrees (Pack.step 52 1 (grid 16 1 false) (readAt state12at52)) (broadAt nh) 42 47 :=
  agree (by decide +kernel)
theorem n1b47 : Agrees (Pack.step 52 1 (grid 16 1 false) (readAt state12at52)) (broadAt nh) 47 53 :=
  agree (by decide +kernel)
theorem n1all : Agrees (Pack.step 52 1 (grid 16 1 false) (readAt state12at52)) (broadAt nh) 0 53 :=
  (((((n1b0.join n1b19).join n1b29).join n1b36).join n1b42).join n1b47)

theorem s1all : Agrees (Pack.step 52 1 (grid 16 1 true) (readAt state12at52)) (broadAt sh) 0 53 :=
  reuse n1all (agree (by decide +kernel)) (agree (by decide +kernel))

theorem w1all : Agrees (Pack.step 52 1 (grid 32 1 false) (readAt state12at52)) (broadAt wh) 0 53 :=
  reuse n1all (agree (by decide +kernel)) (agree (by decide +kernel))

theorem n0b0 : Agrees (Pack.step 52 0 start1 (broadAt nh)) (rootAt nr) 0 19 :=
  agree (by decide +kernel)
theorem n0b19 : Agrees (Pack.step 52 0 start1 (broadAt nh)) (rootAt nr) 19 29 :=
  agree (by decide +kernel)
theorem n0b29 : Agrees (Pack.step 52 0 start1 (broadAt nh)) (rootAt nr) 29 36 :=
  agree (by decide +kernel)
theorem n0b36 : Agrees (Pack.step 52 0 start1 (broadAt nh)) (rootAt nr) 36 42 :=
  agree (by decide +kernel)
theorem n0b42 : Agrees (Pack.step 52 0 start1 (broadAt nh)) (rootAt nr) 42 47 :=
  agree (by decide +kernel)
theorem n0b47 : Agrees (Pack.step 52 0 start1 (broadAt nh)) (rootAt nr) 47 53 :=
  agree (by decide +kernel)
theorem n0all : Agrees (Pack.step 52 0 start1 (broadAt nh)) (rootAt nr) 0 53 :=
  (((((n0b0.join n0b19).join n0b29).join n0b36).join n0b42).join n0b47)

theorem s0b0 : Agrees (Pack.step 52 0 start1 (broadAt sh)) (rootAt sr) 0 19 :=
  agree (by decide +kernel)
theorem s0b19 : Agrees (Pack.step 52 0 start1 (broadAt sh)) (rootAt sr) 19 29 :=
  agree (by decide +kernel)
theorem s0b29 : Agrees (Pack.step 52 0 start1 (broadAt sh)) (rootAt sr) 29 36 :=
  agree (by decide +kernel)
theorem s0b36 : Agrees (Pack.step 52 0 start1 (broadAt sh)) (rootAt sr) 36 42 :=
  agree (by decide +kernel)
theorem s0b42 : Agrees (Pack.step 52 0 start1 (broadAt sh)) (rootAt sr) 42 47 :=
  agree (by decide +kernel)
theorem s0b47 : Agrees (Pack.step 52 0 start1 (broadAt sh)) (rootAt sr) 47 53 :=
  agree (by decide +kernel)
theorem s0all : Agrees (Pack.step 52 0 start1 (broadAt sh)) (rootAt sr) 0 53 :=
  (((((s0b0.join s0b19).join s0b29).join s0b36).join s0b42).join s0b47)

theorem w0b0 : Agrees (Pack.step 52 0 start1 (broadAt wh)) (rootAt wr) 0 19 :=
  agree (by decide +kernel)
theorem w0b19 : Agrees (Pack.step 52 0 start1 (broadAt wh)) (rootAt wr) 19 29 :=
  agree (by decide +kernel)
theorem w0b29 : Agrees (Pack.step 52 0 start1 (broadAt wh)) (rootAt wr) 29 36 :=
  agree (by decide +kernel)
theorem w0b36 : Agrees (Pack.step 52 0 start1 (broadAt wh)) (rootAt wr) 36 42 :=
  agree (by decide +kernel)
theorem w0b42 : Agrees (Pack.step 52 0 start1 (broadAt wh)) (rootAt wr) 42 47 :=
  agree (by decide +kernel)
theorem w0b47 : Agrees (Pack.step 52 0 start1 (broadAt wh)) (rootAt wr) 47 53 :=
  agree (by decide +kernel)
theorem w0all : Agrees (Pack.step 52 0 start1 (broadAt wh)) (rootAt wr) 0 53 :=
  (((((w0b0.join w0b19).join w0b29).join w0b36).join w0b42).join w0b47)

theorem nPrice : price 16 52 1 false = launch 52 (weights 16) (rootAt nr) :=
  checkpoint depth12at52 false n1all n0all

theorem sPrice : price 16 52 1 true = launch 52 (weights 16) (rootAt sr) :=
  checkpoint depth12at52 true s1all s0all

theorem wPrice : price 32 52 1 false = launch 52 (weights 32) (rootAt wr) :=
  checkpoint depth12at52 false w1all w0all

theorem narrowCost52 : Pack.cost 16 52 1 ≤ upper 0 52 * 2^48 := by
  rw [cost_eq (.inl rfl),← fee_eq (.inl rfl),fee,if_pos rfl,sPrice,nPrice]
  decide +kernel

theorem wideCost52 : Pack.cost 32 52 1 ≤ upper 1 52 * 2^48 := by
  rw [cost_eq (.inl rfl),← fee_eq (.inl rfl),fee,if_neg (by decide : (32:ℕ) ≠ 16),wPrice]
  decide +kernel

end
end Pair54.Row.Live.High.Cache.Slice
