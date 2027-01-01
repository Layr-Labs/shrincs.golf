-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.DPInputs

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign
namespace DP
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
def launch : Instr := .JAL .x0 (Shrink.atDist 0 2969)
def finish : Code :=
  load .x2 0xfce680 ++ [.LUI .x1 1,.JAL .x0 (Shrink.atDist 3753 1)]
def startup : Code := engines ++ (copies ++ (code 2839 2991 plan ++ finish))

variable {im : Image} {m : ShrincsGolf.Message} {pk : PublicKey} {sig : Bytes 2748}
  {s : MachineState}

theorem finish_ok (f : Located im 3750 finish)
    (mem : Rebuilt.Clock.Local.Layer.StaticData s)
    (win : Window (Price.startAt im m pk sig) s 0xfce680 (2^24)) :
    ∃ u, ReadyAt u m pk sig ∧ Goes im 3750 1 s (u.setReg .x1 4096) 4 := by
  unfold finish at f
  let t := run s (load .x2 0xfce680)
  let u := t.setPC 4096
  have path : Goes im 3750 3752 s t 2 := straight (front f) rfl ⟨rfl,rfl,trivial⟩
  have at1 := after f
  have go : Goes im 3752 3753 t (t.setReg .x1 4096) 1 :=
    basic at1.head rfl rfl
  have return' := jumpAbs (i:=3753) (j:=1) (by decide) at1.tail.head (t.setReg .x1 4096)
  have static' : Rebuilt.Clock.Local.Layer.StaticData u := fun i hi => mem i hi
  have win' : Window (Price.startAt im m pk sig) u 0xfce680 (2^24) := fun _ h a => win _ h a
  exact ⟨u,⟨rfl,const_eq (x:=0xfce680) (by decide +kernel),live static' win',static'⟩,
    ((path.trans go).trans return').finish rfl⟩

theorem at_start (s : MachineState) (e : s.pc = addr 0) : s.setPC (addr 0) = s := by
  rw [← e];rfl

theorem start_eq (im : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2748) :
    (Price.startAt im m pk sig).setPC (addr 0) = Price.startAt im m pk sig := by
  have e : (Price.startAt im m pk sig).pc = addr 0 :=
    A156.DirectMeter.entry_pc (A156.Yukon.submitted (A156.Images.solo im)) (m,pk,sig)
  exact at_start _ e

theorem boot_one (entry : Here im 0 launch) (loc : Located im 2839 startup) (d : im.data = data)
    (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2748) :
    ∃ u, ReadyAt u m pk sig ∧ ∃ n c, c ≤ 69966 ∧
      Steps im (Price.startAt im m pk sig) n c (Price.resumed u) := by
  have g := jumpAbs (i:=0) (j:=2969) (by decide) entry (Price.startAt im m pk sig)
  obtain ⟨words,zero⟩ := ram d m pk sig
  rw [startup,Located.append,Located.append,Located.append,engine_len,code_len] at loc
  obtain ⟨u,a,w,c⟩ := init loc.2.1 words zero
  obtain ⟨v,b,w',static'⟩ := tables loc.1 loc.2.2.1 c
  obtain ⟨t,ready,last⟩ := finish_ok loc.2.2.2 static' (w.trans w')
  obtain ⟨n,cost,cap,steps⟩ := ((g.trans a).trans b).trans last
  rw [start_eq] at steps
  exact ⟨_,ready,n,cost,cap,steps⟩

theorem boots (linked : Graph.Linked im) (entry : Here im 0 launch) (loc : Located im 2839 startup)
    (d : im.data = data) : Price.Boots im 69966 := by
  choose f good path using boot_one entry loc d
  exact ⟨linked,⟨f,good⟩,path⟩
end DP
end A156.Compact
