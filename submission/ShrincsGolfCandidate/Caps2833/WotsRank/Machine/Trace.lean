import ShrincsGolfCandidate.F5_2871.Machine.RvPath

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000

abbrev OpLine := Word × BitVec 32

def traceRun (cfg : Config) : List OpLine → Word → SymState → Option Result
  | [],pc,σ => some ⟨σ,.c pc,.endOfCode,0,0⟩
  | (addr,w)::tail,pc,σ =>
    if addr≠pc then none else
    match decodeInstruction w with
    | none => none
    | some i =>
      match classify i with
      | none => none
      | some m =>
        match symMicro cfg pc σ m with
        | none => none
        | some (σ',ctl) =>
          match literalNext pc ctl with
          | none => none
          | some pc' =>
            match traceRun cfg tail pc' σ' with
            | none => none
            | some r => some {r with steps:=r.steps+1, cycles:=instructionCycles i+r.cycles}

def Located (image : Image) (tape : List OpLine) : Prop :=
  ∀ x∈tape, CodeAt image x.1 [x.2]

theorem traceRun_sound (cfg : Config) (im : Image) (s : MachineState) (tape : List OpLine)
    (pc : Word) (σ : SymState) (r : Result) (code : Located im tape)
    (run : traceRun cfg tape pc σ=some r) (ok : ∀ o∈r.st.obl, o.holds s) :
    Steps im (σ.toState s pc) r.steps r.cycles (r.toState s) ∧ σ.obl⊆r.st.obl := by
  induction tape generalizing pc σ r with
  | nil =>
    simp only [traceRun,Option.some.injEq] at run; subst r
    exact ⟨Steps.refl _,List.Subset.refl _⟩
  | cons hd tail ih =>
    obtain ⟨addr,w⟩:=hd
    simp only [traceRun] at run
    split at run
    · cases run
    next eq =>
      have eq' : addr=pc := by simpa using eq
      subst addr
      obtain hc:=code (pc,w) (List.mem_cons_self ..)
      have ct : Located im tail := fun x h=>code x (List.mem_cons_of_mem _ h)
      split at run
      · cases run
      next ins hd =>
        split at run
        · cases run
        next micro hm =>
          split at run
          · cases run
          next σ' ctl hsym =>
            split at run
            · cases run
            next nextp hn =>
              split at run
              · cases run
              next res htail =>
                simp only [Option.some.injEq] at run; subst r
                obtain ⟨step,sub⟩:=ih nextp σ' res ct htail ok
                obtain ⟨inc,exec⟩:=symMicro_sound hsym s (fun o ho=>ok o (sub ho))
                refine ⟨Steps.step ((hc.fetch _ rfl).trans hd) ?_ step,List.Subset.trans inc sub⟩
                rw [classify_sound hm,exec,literalNext_sound hn]

#print axioms traceRun_sound
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000

abbrev Guard := E × Word
abbrev GuardsHold (s : MachineState) (g : List Guard) := ∀ p∈g, p.1.eval s=p.2

def firstPc (t : List OpLine) (exit : Word) : Word := match t with | []=>exit | x::_=>x.1

def edge (pc dst : Word) : Option E → Option (List Guard)
  | none => if pc+4=dst then some [] else none
  | some (.c v) => if v=dst then some [] else none
  | some e => some [(e,dst)]

theorem edge_sound (s : MachineState) (pc dst : Word) (ctl : Option E) (g : List Guard)
    (ok : edge pc dst ctl = some g) (truth : GuardsHold s g) : nextPc s pc ctl=dst := by
  cases ctl with
  | none => simp only [edge] at ok; split at ok <;> simp_all [nextPc]
  | some e =>
    cases e with
    | c v => simp only [edge] at ok; split at ok <;> simp_all [nextPc,E.eval]
    | _ => simp only [edge,Option.some.injEq] at ok; subst g; exact truth _ (List.mem_cons_self ..)

def branchRun (cfg : Config) (exit : Word) : List OpLine → SymState → Option (Result × List Guard)
  | [],σ => some (⟨σ,.c exit,.endOfCode,0,0⟩,[])
  | (pc,w)::tail,σ =>
    match decodeInstruction w with
    | none => none
    | some i =>
      match classify i with
      | none => none
      | some m =>
        match symMicro cfg pc σ m with
        | none => none
        | some (σ',ctl) =>
          match edge pc (firstPc tail exit) ctl with
          | none => none
          | some gs =>
            match branchRun cfg exit tail σ' with
            | none => none
            | some (r,rest) => some ({r with steps:=r.steps+1, cycles:=instructionCycles i+r.cycles},gs++rest)

theorem branchRun_sound (cfg : Config) (im : Image) (s : MachineState) (exit : Word) (tape : List OpLine)
    (σ : SymState) (r : Result) (g : List Guard) (code : Located im tape)
    (run : branchRun cfg exit tape σ=some (r,g)) (ok : ∀ o∈r.st.obl, o.holds s) (truth : GuardsHold s g) :
    Steps im (σ.toState s (firstPc tape exit)) r.steps r.cycles (r.toState s) ∧ σ.obl⊆r.st.obl := by
  induction tape generalizing σ r g with
  | nil =>
    simp only [branchRun,Option.some.injEq,Prod.mk.injEq] at run
    obtain ⟨rfl,rfl⟩:=run
    exact ⟨Steps.refl _,List.Subset.refl _⟩
  | cons hd tail ih =>
    obtain ⟨pc,w⟩:=hd
    have hc:=code (pc,w) (List.mem_cons_self ..)
    have ct : Located im tail := fun x h=>code x (List.mem_cons_of_mem _ h)
    simp only [branchRun] at run
    split at run
    · cases run
    next ins hd =>
      split at run
      · cases run
      next micro hm =>
        split at run
        · cases run
        next σ' ctl hsym =>
          split at run
          · cases run
          next gs hg =>
            split at run
            · cases run
            next res rest htail =>
              simp only [Option.some.injEq,Prod.mk.injEq] at run
              obtain ⟨rfl,rfl⟩:=run
              have ge:=edge_sound s _ _ _ _ hg (fun x hx=>truth x (List.mem_append_left _ hx))
              obtain ⟨st,sub⟩:=ih σ' res rest ct htail ok (fun x hx=>truth x (List.mem_append_right _ hx))
              obtain ⟨inc,step⟩:=symMicro_sound hsym s (fun o ho=>ok o (sub ho))
              refine ⟨Steps.step ((hc.fetch _ rfl).trans hd) ?_ st,List.Subset.trans inc sub⟩
              rw [classify_sound hm]
              change micro.exec (σ.toState s pc) = _
              rw [step,ge]

#print axioms branchRun_sound
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine
end
