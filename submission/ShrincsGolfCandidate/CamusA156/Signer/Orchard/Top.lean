-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Signer.Orchard.All
import ShrincsGolfCandidate.CamusA156.Signer.Orchard.Mirror
import ShrincsGolfCandidate.CamusA156.Signer.Scan.Root
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option linter.all false

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

namespace A156.Sign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv (execute_ordinary execute_hash)
open A156.Yukon (log log_map log_query log_pure log_bind)
open Pack A156.Flow A156.Frozen A156.Trace A156.Paid
open A156.Sampling (Position Answer)
open Gather (mv)
open Layout (fetch headerOK as_rd)
open Compress (fromHash toHash lifted firstWord secondWord)
open A156.Sign.Field (pool bank Loaded)
open Compress (Parts)
open A156.VerifyWalk.Terminal (cells)
open Setup (Cell)
open Route (Tape)
open Join (Effect)
open Ladder (ordinaryAt foldAt scratch address Sides)
open Generate (ForEach Seed)
open Canopy (Data Histories Patch edge)
open Setup (slot rowBase)
open Record (bind_plays play_pure)
namespace Orchard

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {level : Layer} {tree lf g v addr cnt fee first last src : Nat}
    {s₀ : MachineState} {pre : Pre} {rows rest : List Row} {row : Row}
    {groups : List (List Row)} {nd : Node} {p₀ : Position} {lg : Log}

variable {ctx : LayerPlan} {f : FieldAt} {tag : Nat}


variable {sk : Secret} {msg : A156.Paid.Message} {book : List Nat}
    {top : List Node} {sel : Option Pick}

def initTop := many [li .x1 4096,li .x25 3,li .x26 0,
  li .x27 0]

theorem initTop_run (h : Hash) (s : MachineState) :
    Exec h (initTop.reserve 6) s (initTop.next s) 6 0 0 :=
  Pack.exec h ⟨trivial,trivial,trivial,trivial,trivial⟩ (by decide) (by decide)

theorem init_top (a : Seed s key) : Point (initTop.next s) (topPlan key) 0 :=
  ⟨⟨by change 4096≤4096;omega,a.copy (fun _ _=>rfl),
    fun b=>False.elim ((Nat.lt_irrefl 4096) b),rfl,rfl,rfl⟩,rfl⟩

def initMatch := many [li .x1 983040,mv .x27 .x2,li .x28 0,
  li .x29 9864,binary .ADD .x29 .x2 .x29]

theorem initMatch_run (h : Hash) (s : MachineState) :
    Exec h (initMatch.reserve 8) s (initMatch.next s) 8 0 0 :=
  Pack.exec h ⟨trivial,trivial,trivial,⟨trivial,trivial⟩,trivial,trivial⟩ (by decide) (by decide)

structure Static (s : MachineState) (addr : Nat) (book : List Nat) : Prop where
  base : s.getReg .x2=w addr
  table : Setup.Table s addr book

theorem Static.copy (a : Static s addr book) (r : t.getReg .x2=s.getReg .x2)
    (m : Archive.Same s t (toHash+64) (2^24)) : Static t addr book :=
  ⟨r.trans a.base,a.table.copy m⟩

theorem setup_match (a : Static s addr (Setup.pages .top++book)) :
    Setup.Input .top (initMatch.next s) addr 0 := by
  have lim : (initMatch.next s).getReg .x29=s.getReg .x2+w 9864 := by
    rw [← show w 8192 + signExtend12 (BitVec.ofNat 12 9864)=w 9864 by decide +kernel]
    rfl
  have src : (initMatch.next s).getReg .x27=s.getReg .x2+w 0:=rfl
  rw [a.base,w_add] at lim src
  exact ⟨rfl,a.table.take.copy (fun _ _ _=>rfl),src,rfl,lim⟩

theorem Area.image (e : Area s t ctx first last) (b : last ≤ N ctx.level.val) :
    Archive.Same s t (toHash+64) (2^24) := by
  intro x l u
  have c := (pos_bound ctx b).2
  have k:=(upper_range ctx first).2
  have le : stop ≤ toHash+64 ∧ Heap.start ≤ toHash+64 ∧ Heap.stop ≤ toHash+64:=by decide
  exact e x (by omega) (.inr (by omega)) (.inr (by omega)) (.inr (by omega)) (.inr l)

theorem scan_move (a : Scan.Input s sk msg) (e : Archive.Same s t 0 80) : Scan.Input t sk msg :=
  ⟨a.key.copy (fun i l u=>e i l (by omega)),a.msg.copy (fun i l u=>e i (by omega) u)⟩

end Orchard

end A156.Sign

