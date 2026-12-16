-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.SkelParams
set_option Elab.async false
set_option maxHeartbeats 1500000
namespace Pair54.Lane
open ShrincsGolfCandidate.CodeW
open ShrincsGolfCandidate.S2769 (smLaneAt smExtra smMasked)

def Route (U : Nat) := U = 16 ∨ U = 32 ∨ U = 64
def shift (U k o : Nat) := (o + 2*k) % U

theorem label (o x : Nat) (hx : x < 16) :
    smLaneAt 1 (child 0 o x) = o / 2 % 8 := by
  change (o * 16 + x) % 512 / 32 % 8 = _
  omega

theorem extra (o x y : Nat) (hx : x < 16) :
    smExtra 1 (child 0 o x) y = decide (o / 2 % 8 < 3) := by
  simp [smExtra, smMasked, label o x hx]

-- U = 16 wraps at 256 even though child itself always takes the remainder by 512.
theorem translate {U : Nat} (hu : Route U) (k o x : Nat) (ho : o < U) (hx : x < 16) :
    child 0 (shift U k o) x = (child 0 o x + 32*k) % nOwners U 1 := by
  have E : nOwners U 1 = if U = 16 then 256 else 512 := by
    rcases hu with rfl | rfl | rfl <;> decide
  rw [E]
  change ((shift U k o) * 16 + x) % 512 = ((o*16+x)%512 + 32*k) % _
  unfold shift
  rcases hu with rfl | rfl | rfl <;> norm_num <;> omega

theorem invariants {U : Nat} (hu : Route U) (k o x y : Nat) :
    (shift U k o) % 2 = o % 2 ∧
    child 0 (shift U k o) x % 32 = child 0 o x % 32 ∧
    child 1 (child 0 (shift U k o) x) y = child 1 (child 0 o x) y ∧
    shift U k o / 2 % 8 = (o / 2 + k) % 8 := by
  simp only [child, roundL, show 0 < 2 by decide, show 1 < 2 by decide, if_true,
    show (2 : Nat)^4 = 16 by decide, shift]
  rcases hu with rfl | rfl | rfl <;> omega

theorem aliases {U : Nat} (hu : Route U) (k o p : Nat) (ho : o < U) (hp : p < U) :
    (shift U k o = shift U k p ↔ o = p) ∧
    (shift U k o % 32 = shift U k p % 32 ↔ o % 32 = p % 32) := by
  unfold shift
  rcases hu with rfl | rfl | rfl <;> omega

def rotate (k : Fin 8) : Fin 64 ≃ Fin 64 where
  toFun a := ⟨shift 64 k.val a.val, Nat.mod_lt _ (by decide)⟩
  invFun a := ⟨(a.val + 64 - 2*k.val) % 64, Nat.mod_lt _ (by decide)⟩
  left_inv a := by
    apply Fin.ext
    change (shift 64 k.val a.val + 64 - 2*k.val) % 64 = a.val
    unfold shift
    omega
  right_inv a := by
    apply Fin.ext
    change shift 64 k.val ((a.val + 64 - 2*k.val) % 64) = a.val
    unfold shift
    omega

theorem project {U : Nat} (hu : Route U) (k : Fin 8) (a : Fin 64) :
    (rotate k a).val % U = shift U k.val (a.val % U) := by
  change shift 64 k.val a.val % U = _
  unfold shift
  rcases hu with rfl | rfl | rfl <;> omega

-- One lane draw chooses the entire conditional evaluation, including a common square.
theorem mixture (synth raw : ℚ) :
    umean (Fin 8) (fun i => if i.val < 3 then synth else raw) =
    (3*synth + 5*raw)/8 := by
  unfold umean
  rw [Fintype.card_fin]
  simp [Fin.sum_univ_succ]
  ring
end Pair54.Lane
