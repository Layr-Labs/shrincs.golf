-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.DPCopy
import ShrincsGolfCandidate.CamusA156.Compact.VerifyView

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign
namespace DP
open A156.Clock.Local
open A156.Clock.Local.Data (inputs length_bytes below)
variable {im : Image} {m : ShrincsGolf.Message} {pk : PublicKey} {sig : Bytes 2748}
   {s : MachineState}

theorem position (e : im.data = data) : dataBase im = pos 25202 := by
  rw [dataBase,e,data_len]
  rfl

theorem high_read (e : im.data = data) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2748)
    (a : Nat) (above : 2828 ≤ a) (lim : a < 2^24) :
    rd (Price.startAt im m pk sig) a = rd (write initialMachine (pos 25202) im.data) a := by
  have skip (n : Nat) (bs : List Byte) (s : MachineState) (h : n+bs.length ≤ 2828) :
      (s.writeBytesAsWords (w n) bs).getMem (w a) = s.getMem (w a) := by
    apply below
    rw [w_nat (by omega),w_nat (by omega)]
    omega
  change (inputs im m pk sig).getMem (w a) = _
  unfold inputs
  rw [position e]
  change ((((write initialMachine (pos 25202) im.data).writeBytesAsWords (w 48) _).writeBytesAsWords
    (w 32) _).writeBytesAsWords (w 80) _).getMem (w a) = _
  rw [skip 80 _ _ (by rw [length_bytes]),skip 32 _ _ (by rw [length_bytes];decide),
    skip 48 _ _ (by rw [length_bytes];decide)]
  rfl

theorem ram (e : im.data = data) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2748) :
    Words (Price.startAt im m pk sig) (pos 25202) (head++tail) ∧
      Cursor (Price.startAt im m pk sig) 0 := by
  have cap : pos 25202+8*(head++tail).length ≤ 2^24 := by
    rw [List.length_append,head_len,tail_len];decide
  have words := get_words initialMachine (xs:=head++tail) e (position e) cap
  constructor
  · intro k hk
    rw [high_read e m pk sig _ (by unfold pos;omega) (by omega)]
    exact words _ _
  · refine ⟨by decide,fun _ h => False.elim (by omega),?_⟩
    intro k _ hk
    have outside := write_window initialMachine im.data (p:=pos 25202)
      (by decide) (by rw [e,data_len];decide)
    rw [high_read e m pk sig _ (by unfold pos;omega) (by unfold pos;omega),
      outside _ (by unfold pos;omega) (.inr (.inl (by unfold pos;omega)))]
    rfl

theorem live (data : Rebuilt.Clock.Local.Layer.StaticData s)
    (win : Window (Price.startAt im m pk sig) s 0xfce680 (2^24)) :
    Entry.Kept s m pk sig := by
  have stored : Data.Stored (Price.startAt im m pk sig) 32 pk ∧
      Data.Stored (Price.startAt im m pk sig) 48 m ∧ Data.Stored (Price.startAt im m pk sig) 80 sig :=
    Data.buffers im im im m pk sig
  refine ⟨?_,stored.1.keep ?_,stored.2.1.keep ?_,stored.2.2.keep ?_⟩
  · intro l j hl hj
    exact (Rebuilt.Clock.Local.Layer.original data (Data.slot l j) (by unfold Data.slot;omega)
      (.inl (by unfold Data.slot;omega))).trans (Data.named_bytes ⟨l,hl⟩ ⟨j,hj⟩)
  all_goals
    intro k hk
    apply win.plain
    all_goals omega
end DP
end A156.Compact
