import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.Catalog
import ShrincsGolfCandidate.Caps2833.WotsRank.Table

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
abbrev Cell (t : HalfTable) (off width i : Nat) :=
  readValue verifyChunk (off+4*width*i) width = t.raw i

theorem read_signed_cell (t : HalfTable) {off width i : Nat} (checked : Cell t off width i)
    (bound : off+4*width*i+4*width≤424788) (aligned : off%4=0) :
    readValue signChunk (off+4*width*i) width = t.raw i := by
  have a : (off+4*width*i)%4=0 := by
    rw [Nat.add_mod,aligned,Nat.mul_assoc,Nat.mul_mod_right,Nat.zero_add]
  exact (common_value _ _ bound a).trans checked
end ShrincsGolfCandidate.Caps2833.WotsRank.Memory
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
structure RomOffsets where
  desc : Nat
  link : Nat
  cap : Nat
  mass : Nat
  len : Nat
  count : Nat
  limit : Nat

def chunkFor (signing : Bool) := if signing then signChunk else verifyChunk

def readSmall (chunk : Nat → Nat) (offset bits : Nat) : Nat :=
  ((chunk (offset/256)) >>> (8*(offset%256))) % (2^bits)
def signOffsets : RomOffsets := ⟨425208,428184,428552,425176,425200,425048,0⟩
def verifyOffsets : RomOffsets := ⟨425304,428280,428648,425272,425296,425016,425144⟩
def offsetsFor (signing : Bool) := if signing then signOffsets else verifyOffsets

structure Desc where
  id : Nat
  offset : Nat
  width : Nat
  t : HalfTable

abbrev Header (s : Bool) (x : Desc) : Prop :=
  let addr := (offsetsFor s).desc+24*x.id
  let get := readSmall (chunkFor s)
  get addr 32=x.offset ∧ get (addr+4) 16=x.t.mass ∧ get (addr+6) 16=x.width ∧
  get (addr+8) 64 + 2^64 * get (addr+16) 64 = x.t.total

abbrev Linked (s : Bool) (layer col cap : Nat) (x : Desc) : Prop :=
  readSmall (chunkFor s) ((offsetsFor s).link+2*(23*layer+col)) 16=x.id ∧
  readSmall (chunkFor s) ((offsetsFor s).cap+4*(23*layer+col)) 32=cap

abbrev Cells (s : Bool) (x : Desc) : Prop := ∀ i : Fin (x.t.mass/2+1),
  readValue (chunkFor s) (x.offset+4*x.width*i.val) x.width = x.t.raw i.val

abbrev SafeDesc (x : Desc) : Prop :=
  x.offset%4=0 ∧ x.offset+4*x.width*(x.t.mass/2+1)≤424788 ∧
  0<x.width ∧ x.width≤4 ∧ x.t.mass<2048 ∧ x.t.total<2^128

theorem signCells_of_verify (x : Desc) (safe : SafeDesc x) (h : Cells false x) : Cells true x := by
  intro i
  have range := i.isLt
  have a : x.offset+4*x.width*i.val+4*x.width ≤ 424788 := by
    have bound := Nat.mul_le_mul_left (4*x.width) (show i.val+1≤x.t.mass/2+1 by omega)
    rw [Nat.mul_add_one] at bound
    have := safe.2.1
    omega
  exact read_signed_cell x.t (h i) a safe.1

abbrev LayerHeader (s : Bool) (l len m count limit : Nat) : Prop :=
  let o:=offsetsFor s
  let get:=readSmall (chunkFor s)
  get (o.len+l) 8=len ∧ get (o.mass+2*l) 16=m ∧
  get (o.count+16*l) 64+2^64*get (o.count+16*l+8) 64=count ∧
  (s=false → get (o.limit+16*l) 64+2^64*get (o.limit+16*l+8) 64=limit)
end ShrincsGolfCandidate.Caps2833.WotsRank.Memory
end
