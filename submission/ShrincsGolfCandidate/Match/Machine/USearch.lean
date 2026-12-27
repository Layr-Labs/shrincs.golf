-- Modified 2026-12-18 by Kasimir for the paired HT0 signer.
-- Modified 2026-12-18 by Kasimir. Link the clipped signer offer and preserve its static table frame.
import ShrincsGolfCandidate.ProofArchive
import ShrincsGolfCandidate.Match.Machine.KeygenTopOk
import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.Match.Machine.UFts
import ShrincsGolfCandidate.Match.Machine.SrAll
import ShrincsGolfCandidate.Match.Machine.RvsPack
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.Twins
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.MemPreds
open Survive.Link Packed ShrincsGolfCandidate.S2769.Scheme
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
proof_archive 749 "VVK7bgMxDNvzFQa6tEAH2fIzQJfOnbsUHXxnCcjUIRny+VEvd7a8maZFUaIbsVn/Gpmz+bpcb+b183L7ptWgezPnD/NzMgbuAOChYHpB976hCGU5UMhlWR3uKBWNwEml3dAuFL315aCt89kv/XHwttrOYYWKHWVPa9ZCclFzL4WaY5cFajUMt8QuLMO7lJYhlGyB/ydPeiUhPY2u4gB2xMxy7v7EoMUyjYYZxzAo5Bg0TBzgEod3YRIoIQtIqdMWUsu9K8qCU1GoDQStIjjtiCp6p3aEeaBYUeUEGSiO0SSkKTVJRg2D0zCMKnDZ0ECcCjNEVkJWvkRRgc9dk1qvrDpqbvpHHG1XftLBH6VMYeakz8b9nh4="
shrincs_block binit := symRun { noAlias := true } ((code.drop 0).take 5) 0x260c#64 5
shrincs_block bvisit := symRun { noAlias := true } ((code.drop 5).take 4) 0x2620#64 4
shrincs_block bcall := symRun { noAlias := true } ((code.drop 9).take 7) 0x2630#64 7
shrincs_block btest := symRun { noAlias := true } ((code.drop 16).take 1) 0x264c#64 1
shrincs_block bindex := symRun { noAlias := true } ((code.drop 17).take 6) 0x2650#64 6
shrincs_block bvalue := symRun { noAlias := true } ((code.drop 23).take 6) 0x2668#64 6
shrincs_block bwrite := symRun { noAlias := true } ((code.drop 29).take 5) 0x2680#64 5
shrincs_block bdescend := symRun { noAlias := true } ((code.drop 34).take 3) 0x2694#64 3
shrincs_block brefs := symRun { noAlias := true } ((code.drop 37).take 3) 0x26a0#64 3
shrincs_block bdone := symRun { noAlias := true } ((code.drop 40).take 2) 0x26ac#64 2
shrincs_block bparity := symRun { noAlias := true } ((code.drop 42).take 2) 0x26b4#64 2
shrincs_block bright := symRun { noAlias := true } ((code.drop 44).take 2) 0x26bc#64 2
shrincs_block bup := symRun { noAlias := true } ((code.drop 46).take 2) 0x26c4#64 2
shrincs_block bsuccess := symRun { noAlias := true } ((code.drop 48).take 1) 0x26cc#64 1
structure Installed (im : Image) (sortPC : Word := 0x3560) : Prop where
  enter : CodeAt im twinPC [0x2980006f#32]
  body : CodeAt im 0x260c code
  sort : CodeAt im sortPC CODE_sort
section
variable (resume batch : List (BitVec 32)) (main fail : BitVec 32)
    (rest : List (BitVec 32)) (extra : List Byte)
def signer := Left.marked resume batch main fail 0x2980006f (code ++ rest) extra
theorem size (space : resume.length+batch.length = 53) :
    (signer resume batch main fail rest extra).byteSize =
      132256 + 4*rest.length + extra.length := by
  rw [signer,Left.marked_size _ _ _ _ _ _ _ space,List.length_append,
    show code.length = 49 from rfl]; omega
theorem valid (space : resume.length+batch.length = 53)
    (he : extra.length ≤ 63776) (ha : extra.length % 16 = 0)
    (hb : 132256 + 4*rest.length + extra.length < MAX_PROGRAM_BYTES) :
    (signer resume batch main fail rest extra).Valid ⟨2753⟩ layout69 := by
  apply Left.marked_valid _ _ _ _ _ _ _ space he ha
  rw [List.length_append,show code.length = 49 from rfl]; omega
theorem linked (space : resume.length+batch.length = 53) (hb : 939+rest.length < 2^32) :
    let im := signer resume batch main fail rest extra
    Installed im (fallbackSort offerPre) ∧ Left.Marked im ∧ (∀ {cl : Prop}, cl → Linked im cl) ∧ Guard.Blocks im ∧ CodeAt im 0x2414 Guard.pickCode ∧
    CodeAt im startPC [main] ∧ CodeAt im outPC [fail] ∧ CodeAt im 0x26d0 rest := by
  have len : (code ++ rest).length = 49+rest.length := List.length_append
  obtain ⟨h,retry,guard,pick,enter,stop,win,c⟩ :=
    Left.marked_linked resume batch main fail 0x2980006f (code ++ rest) extra space (by omega)
  refine ⟨⟨win,?_,h.sorter⟩,h,retry,guard,pick,enter,stop,?_⟩
  · have a := CodeAt.sub c 0 49 (by omega)
    rw [List.drop_zero,← show code.length = 49 from rfl,List.take_left] at a
    exact a
  · have a := CodeAt.sub c 49 rest.length (by omega)
    rw [show (code ++ rest).drop 49 = rest from rfl,List.take_length] at a
    exact a
end
abbrev W := BitVec.ofNat 64
def cell (i : Nat) := 0x60000+32*i
def Index (s : MachineState) (i j : Nat) := s.getMem (W (cell i+24)) = W (j+1)
structure At (s : MachineState) (i : Nat) : Prop where
  id : s.getReg .x8 = W i
  table : s.getReg .x18 = 0x40000
  heap : s.getReg .x19 = 0x60000
variable {im : Image} {s t u : MachineState} {i j eb n : Nat}
proof_archive 7507 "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"
variable {im : Image} {s t u : MachineState} {i j eb n : Nat}
proof_archive 4091 "vVbdatxGFL7PUxwoBKmeCu96vUlsxyUuvgg0NdglSzCuGEmz1tRaSasZrXdJC4VCSe76BulFoekT9L6P4ifpmR/9rZS/Umoba+acmTNnvvOdM0fGLCvYAiImQpZG4MQhHMDTVEiaJCwCvnDByZVMePh5DLvr8fTRBIUUZU8kCOA4iTnOOBzBaHc8ce8B/rxMoEDhN1T+CM5aG7hm8pxdg7ce7aOlGTjJzsjF3Zst7dRoC6090NbuXv0MksCFZDmeuMBjp/grUf4HyMaz8a6WoF8SnPHn6JpZUNse40LRnqJeHwDwjC1Ol2elFDxicOmELEmMjZ3xhLRme2OXNFr0saNXc1xxhR7KlvGnacTWtVOJdqstw20KrscQbHBHTFcM8oIpgdgszsvUF1mJ4QnqOH2VReyJ9EQZQBx6QRZtYG8Ce+AEGwxmiHdA7AQgMrLgK04TNJswCaU+xJrxCiY8mV1IKhmI6mAaRSpyZQPTAxOQBgS3dhUgjGl6zcBpwfoQjo6QC67+7MNOJ7qP0Jivdxa3cEk9HhHqxYzmV1pI8zzZwAmXz1nosaWfzX2ZIYt8ttR6wRc5XM404gTlnoj5XH7N5mrF1SFkC3ZNq6sUZdrHsGBzMQzgg20ASyjmiRI1R2cpund5zkSZSC8LEn4tiDapwCRnSuBh7thRnCWRIE8QUY+taEJOzUdBTOwdLENoGDIhntME8SgUomb47PTZ2fkL/+TFt6cX5CTLEo+mEd7Ul0XJiHG0muKXWOAMZHhMV5DN8b/BWePkWlZIHc/qFjUlygrHBZYIZ4mkmGVFhME3KYUZA0t4bC/A52rS4YlJDhdkzNIqo+1qlgg2tKW7QRUIs1Q0BzbU074x5dfWkWi0ZXF/avZAmc4xHlrVEKUTV0lsZC0E5GKz0INK4Bs3WiFHbE5VTHtBrgJrYh2sDPoqKN1UwvLxbuX+lCCttSnr/QyohDVs6hS6++VXWBP1f4P8R8KiBr3jKYO7N28lwULiSaSUUOlAUE9Q/KWPWSdpkDCbfXdv/tQ6VOg/nKOdv/+q8ruf3r08/rQEfk/u4qk8lUUGOcR5E+kFF5i4N+ZVUa+OGt6gGwgVVtS31ViR5gD33r3+rebWjeZVQx1rck5VqctNeuD7Va/V9uxsD5+J17/Xqw4qxqONvGWe1MtdXUWKkAomAL285TJWgflBVZOjw2ONQZUJhbmqiVsFZ4svVeb6idRm+yTG1wbdwqtYAw2zlSnkJ+FzP8XQORpBH5yzwuNpoc503WFlYpRXJhrKjn6uSGNNffJMqHUm8OYebHnYTqiZJmanCPH0+4GqpNHTF7E8aZGhd3x9rrT9S0DDm49rXmjowsug7kxiNQww8mMTDyfJUDDSAe93Nq22Rxeb4FMaFAfLXaC8MOXN9iu6ulWONQ2DaWG6OzS1beX8lM7m7tVPkJOmZufVUjPpdh0DPUeGlWTovZzswvhjGw60MdxtoO0DlaUGTp2zo8+mk1aqNryqql2PTrOhZ85w6bAqYD7eelTJOl1CXup2p6ZI0D7dlKty613w85DUl6oK/leL/Cy3D7xqa1J2VR2x7MOa04LLzTCw421gS+VkF9iVdtJYGX61k+y228c9hPv37xt41asb9Ls48e7F3ZZNxGjcKi32GnVAiTP+bvQF1mBVA6vi8KFXQRnu9i5pRN5TBU3he7feIlc9wuqxUY2TvM2weNz6iLaP0VOd0yKLPnTMVacgGc4g/LAynOnndRA2eR322GQq42qIUk04B0h1wtNqiKGtiy4rUOKbxybQz4u5/L2+1pbTujnwiZPb3mDp2oGz1S3z61gOs3SyzdKVgsWytIb+Qw3HHHt0zM1jtdA0HcNs3Gm4aBu9bvNxCGxNQ4n91kO05/+Lq5b58D2n/+s9j4+PdW81A/5fdFfnKn6K5xFfKerXbdY/"
variable {d : WalkPlan} {s t u v : MachineState} {i j k : Nat} {tr : Tr} {st : PSt}
proof_archive 6106 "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"
variable {d : WalkPlan} {orig s t u : MachineState} {i j : Nat} {im : Image}
proof_archive 4780 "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"
variable {d : WalkPlan} {orig s t u : MachineState} {i j : Nat} {im : Image}
proof_archive 6821 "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"
open OracleComp ShrincsGolfCandidate.S2769.Machine.Sr.Top
variable {im : Image} {s : MachineState} {J : Job}
proof_archive 3567 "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"
variable {im : Image} {s : MachineState} {J : Job}
proof_archive 6129 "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"
section
variable (resume batch : List (BitVec 32)) (main fail win : BitVec 32)
    (rest : List (BitVec 32)) (extra : List Byte)
def image := signer resume batch main fail (start win rest) extra
theorem image_size (space : resume.length+batch.length = 53) :
    (image resume batch main fail win rest extra).byteSize =
      132300 + 4*rest.length + extra.length := by
  rw [image,size _ _ _ _ _ _ space,show (start win rest).length = 11+rest.length by
    simp [start,clearCode,setupCode]; omega]; omega
theorem image_valid (space : resume.length+batch.length = 53)
    (he : extra.length ≤ 63776) (ha : extra.length % 16 = 0)
    (hb : 132300 + 4*rest.length + extra.length < MAX_PROGRAM_BYTES) :
    (image resume batch main fail win rest extra).Valid ⟨2753⟩ layout69 := by
  apply valid _ _ _ _ _ _ space he ha
  have len : (start win rest).length = 11+rest.length := by simp [start,clearCode,setupCode]; omega
  omega
theorem image_link (space : resume.length+batch.length = 53) (hb : 950+rest.length < 2^32) :
    let im := image resume batch main fail win rest extra
    (∀ {cl : Prop}, cl → SearchAt im (fallbackSort offerPre) cl) ∧ Left.Marked im ∧ Guard.Blocks im ∧ CodeAt im 0x2414 Guard.pickCode ∧
    CodeAt im startPC [main] ∧ CodeAt im outPC [fail] ∧ CodeAt im 0x26d0 [win] ∧
    CodeAt im 0x26fc rest := by
  have len : (start win rest).length = 11+rest.length := by simp [start,clearCode,setupCode]; omega
  obtain ⟨inst,h,retry,guard,pick,enter,stop,c⟩ :=
    linked resume batch main fail (start win rest) extra space (by omega)
  refine ⟨fun cl => ⟨inst,retry cl,CodeAt.sub c 1 3 (by omega),CodeAt.sub c 4 7 (by omega)⟩,
    h,guard,pick,enter,stop,CodeAt.sub c 0 1 (by omega),?_⟩
  have a := CodeAt.sub c 11 rest.length (by omega)
  rw [show (start win rest).drop 11 = rest from rfl,List.take_length] at a
  exact a
end
variable {im : Image} {s t : MachineState} {J : Job} {d : WalkPlan}
proof_archive 1344 "dVTNbtswDL7nKXgZYDerFztFk2btYRhaoOmKBS22Hg3ZomMhjh3Icn562mnYrnuGAXuvPMko+X9rfTBE8uPHjxIljhGEWZEqsDjM4Iklq0XCUhtmV+RxwgSZvE75KXeCIlyhAtd+Nx1wyhKpUB+z/KXE8UlJyYeTgYoxk7gGw+QH5Oc5WFtK4c5XlghOGQOgb7SfjPQHx5+/oS0Hxx9/OuabKVzByDhHcFlJ59o2JJ28IUxrGZTStlIRtqYpl4i1UFp7cCCimG0RAm0SoZFcOxPU3rrbksUn57YGRELmhmjreKQiQV9GCVjBAbI1LpndELESZmkc7fROcBWfunYH2lnajlsnxszsXa2/2hCjHIo0yhL+jzwCvS9pmtpZVdkF73+FtuO11daC9xrGVMmDL7NsDVuwhI559utdPptCTXZ5OD7SttfZrv2iAiKomjFnSGbZQT1Oevr80Ixfb5asJNuhNJ6EHVA6W5bQnIxpytqJLQ/dnZxfnE0u+odORm9Sm3OdNUNC270PpmZUCS0iP8Vlv/VKeV2vEZ8rWYSqkAi36aYg6XOinWcByc5pdc/CWKT4qJhCrXchsw3sYpRIDDLbacwnAjD5oI25w0HPJWqdM6C0JfJrbZgI/bEc3EjsKf45ilDe0HLufDF5+Ya8ubNE9UANOHuPOnui6I3Wq8GatQiIyXXrWKrzVmLThryRCT3e3S78O4oqidjnbZK5o4NGkLkjXdC5wVga1Dw0hCxvSRc4acjq4SbYM0oaabrZ30C81W8GHa+A4/df9L8E70TDzQXTPvNQGMZ7GiSLquZ6xz9wLkEMvTPbbp6YV1Fjr0QN/gI="
shrincs_block bsetup := symRun {} setupCode 0x26e0#64 7
proof_archive 4397 "lVfdbhu5Fb7PUxDoxWpigpBkr7Nwkg0Srxcb76ZxrSRGELgDaobScD2amZAc+Qe9WKDAYntX9AW2FwW6fYLe91H8JP0OOSPNKIrr2pZFHh6ew/PD7xy6TJVGLZhVrq5iUxdskCXsgE2UNEn23DG9iNigIpIV+HrKhlfjfTWM2MEDhp/bX/7MHGcTpyoLXmbZI/w60P/JXNhglHUnh57ynTIKi6Nmea7cqZozcTUee8Gj4XBIS14y6zHsgmG0++UnG0G23elq/RWM8hK/6rOMxh0Nt7/8xCqYdlaalGN0+5e/N5t+t7/Hbn/+21pW1YoJk4OnbHoNKZlcKkZuA8FeL07rIrZlXaRs6j3KskSEgWVwxmB6zaxeVKws8mv24VTZOneinOZ6bnnYIeAu/pooQub5eQQdRs10odjtr7/FHKq4meUcE/pqPre//ot3pv7zLAYVu3XhTIkTZxgnmSzmig30zNuzNtVlqmAxU7lVLI6wFJPeS/ZBz+ICfsvOHzMIfeCadKmMqqRRn02YJSjH4p3MdbolfdI9ECVoL4uqduyY2c+n00AX2h2WFmyCZPWn90m0JtbHYuKkI+qxKNjk+5cn8fee90QmFyoVb4xSz71YsAwyN8lkpWgqcnmtTARhg5OJE3SAbetRRxdy5Ojj69pZncLbl0Y7ZdlxBHNcP3OmNCUZU0oaC3I5dVIXFOy85DLnxQ3PVYEPoknMSQ5Hx4GdLUWVy6K3q0aK8KrmMZ/X/EaZki/q3lYKGbLSTxDy4gb/YiZzf3RK0LqYlXnKXh29en36Pn7x/s3R5DErF2ouI4ajhEyWYqYNoiBhvXW9EzhuHK8czxADXpFzQZGpvuK24g5e5gvXnGiNOsihqm69UiIpDvpO/DAI8MDpa38YccwfDemH+xDohXbRec/BndSv/NTLzstLyK6EK38vHXuyRp3fWBANEPjHah2ysopt6F5d42gtNtPzbENuOJ6XvDriduGfGLKhgS7iwiGQ5376n3/7tSYoLckEa3FLcVXVUhlHtj5mqUrgwNa1F0pBJWEeTgA9OUZdu0HydnQswN1cw+DgjHg6UBgIa5/LqgK0IYKrk5/x6TIuZ9AXe7sxjnPnTQxZFazqmxRwVckUN3512IyGGkcbPyRfXerUZSCXs9maBSOaP2H7ey2osN7xB5Zg4HmaGqZ3wBptmrOF4eCpF+SdF3cvyYp1dUPuWlzZVV5anPO0vPzWyIUHkTZzcX9muA4aCeXtyKDv6dfBE2si98chxorl4AGHP1vV8WpnGAqBV21J36cupdiPxj7U9RQn0fAJBsDgz9v+9sU2o9fUVuWM7CK8uOrBBJDJySlPcl01aHBcTgUZSsUxnnnPzDwWDJrc8qXzw9k3lfimlrlYKCdfSKvONzWmyiYkkPwsaGJ05UqDYiLFJzQpFKC0X2cBWLVwRhaWdbAMC7SRvgfej8Ed4YJFUbNhJrI0xOdOJg+Ed3Lc7N9DzM2ju4Uk5h5CFnwmJPKU92MCvG5YBoN5vX2zFLaK/qcKKZC2ylh+J4+90JUNssg799BNbJEPjpgiEXrVhgx4Fq/aIELIEN8zmV+coGz6Sh6TiKaOsmcx/VGMxaiF1YCqmumc6ayBE0K15kbqjI33uofj64XdcXfhvNmsrmRCdZNqc09uR1mmO5qA/A1vplshgVF9bKahBPmeC61ETU5go52vHnqs/CP6O4/PbftH1AQNRGh2UIgy3a0lQevtz39lL7R7p5JQrWJd/LgdyLNzkrE6S6MEsMX2RsO93lqrBKYGNwQIQxUEgtFNrzzFsMwQBXSzuvys2zn/oK3D/V/ESVlY7mdF6WKiFDrnpYlnEr2sP1lmWrMS5Igl2ZfaZVQp/4QPe/L46wZZQqPGCYfCEO132/GG5sn6LvceLS9KrzJNQHx/KJYSqthuqOj/R0s80fSqaJrhWZ3nb08gNXFX+P9jnVI7v6VZPRYXG80y22FTYsckahxCvnYMeUHOvqtnpTY5PFaoQ/Z71s0uQi6meZlcWF9GtpwGXzfX30mTkgFFqGgjf0YcavGmrNa8G3KTa/jdgmu0O/xyPPIKJt9qhz7JOtvZtsMGYNlBwkUPNyRi895DLKIXa9uUbrs8L6ld9gDvCzYnp2l03qu+ufvYQeCXvv/dePtRYNrW2pUvC4jKc5XS1ChnrrErpITXgV6XkUbW6FoXnxBtQWmtPrJBM7X0Hor9I21ekkrqxGNK3mf+oRbgIIQSRiVfUI1KEHi8G/ASgBc5rgZXV9rxECpCx7h5OobH3qr4LdrSt94SmlHZXL6jK5VQVlHN4MABD2UxJuestrqYs6BiBb0EJ0tUWWc0bhcBy2ApEokXnndJJEb+noZdrV/h0yWKdbkITB2yh20yroXtlqHpQJosh8RcramvT58f/nAU/+HtER41py8nh+/iw/egTIgRDnrQw5euiYS5Abj+Cw=="
end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.Twins
namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv Survive Sr.UO Sr.UO.Retry
namespace Survive.Link
set_option maxRecDepth 8000
proof_archive 1802 "jVTLTttAFN3nK67UjSOi6NrjZyQWBRWpEgtUobJACI3H19jCj8g2hey67Hf2S3rHjjM2BOgm8n2dcx9nklAKSrbZTd0kLWzgMm87sM7y7icpEM4SNqfw41d7JdXj1TojmVBzXic0pJ+cwJYD2qG/rdsFAL6gjX7sxOKLcFZsuugFoTHTNHVCYY8mIvpChMb0RUziUGsrxImJgUBxMNFWItibAzO6jBwZMCFssqfpoYhNNPBmJjIzGpNjZPqyOZriBMoT6EyY7cQTrmPi5InQmOg60awvJ/q4L8+YDnroTfYV+ujb05ltP/QP2GlIPhFNpsIQ/WA0vTCO3XAWdeIx6iA6oRNNDueGrmkkDWMRoWHm9Aij6SUx9g9gAeG0L1e4PImfsnm3XHQZ1Q2VRnn3BVUPXcYCPLjWe9cp8M21DOMd0yakcq22R2oqKhYJy7eon6m5qAsWpNUQy/etirWMuVgnRfb6upGK1ud1yeLt1rGsHnv1Ho0WJNNe3zgofLbSO/YxLIBlnhBn6SaWSzNl3+A44QctDlCTcXogswcviGBAH33jVtq83EJdFTu4NeUrTbHPvJfbLVXJ6t0N6PZWfQOzFD3+vvPV62PN8FVdzQmrvLhjPJXJ6oHAQZtbtwJX//af+qizYXhjPOM919QlPUhz2u+lZAS9t6eSIJadyo7uzyplXkEq8wKe+WMDJjhs9t3NW/TSNXIMne062gvmmoHadd43MOOfU725GfSA/Qgpe79VXbPjLGa44HSX0UFvUt/v6EU4lleSa4pF2zVPqntqCC41yVduPS+5vt+KBrpq6i08Z9QQN6zZ2Pf3z284sK1AC5gLue64yBXLFIrlZ0+g0HtsqPsfgoo38DHbcJPPGJfw6slxWf9iNxNS/i/yU/X+8+aarC7odU3sKvN3s/gH"
variable (resume batch : List (BitVec 32)) (main fail win : BitVec 32)
    (rest : List (BitVec 32)) (extra : List Byte)
theorem lower_size (space : resume.length+batch.length = 53) :
    (lowerImage resume batch main fail win rest extra).byteSize =
      134616 + 4*rest.length + extra.length := by
  rw [lowerImage,Twins.image_size _ _ _ _ _ _ _ space,lower_length]; omega
theorem lower_valid (space : resume.length+batch.length = 53)
    (he : extra.length ≤ 63776) (ha : extra.length % 16 = 0)
    (hb : 134616 + 4*rest.length + extra.length < MAX_PROGRAM_BYTES) :
    (lowerImage resume batch main fail win rest extra).Valid ⟨2753⟩ layout69 := by
  apply Twins.image_valid _ _ _ _ _ _ _ space he ha
  rw [lower_length]; omega
theorem lower_link (space : resume.length+batch.length = 53) (hb : 1529+rest.length < 2^32) :
    let im := lowerImage resume batch main fail win rest extra
    LowerAt im ∧ (∀ {cl : Prop}, cl → Twins.SearchAt im (fallbackSort offerPre) cl) ∧ Left.Marked im ∧ Guard.Blocks im ∧
    CodeAt im 0x2414 Guard.pickCode ∧ CodeAt im Sr.UO.startPC [main] ∧
    CodeAt im outPC [fail] ∧ CodeAt im 0x26d0 [win] ∧ CodeAt im 0x3008 rest := by
  obtain ⟨search,mark,guard,pick,enter,stop,ok,code⟩ :=
    Twins.image_link resume batch main fail win (lowerFolds rest) extra space
      (by rw [lower_length]; omega)
  unfold lowerFolds at code
  obtain ⟨bank,q⟩ := Fold91.split_code code
  obtain ⟨loop,q⟩ := Fold91.split_code q
  obtain ⟨ret,q⟩ := Fold91.split_code q
  obtain ⟨hole,tail⟩ := Fold91.split_code q
  refine ⟨⟨fun _ => loop,fun _ => ret,bank,hole⟩,search,mark,guard,pick,enter,stop,ok,tail⟩
end Survive.Link
theorem sign_fold_code {resume batch : List (BitVec 32)} {main fail win : BitVec 32}
    {rest : List (BitVec 32)} {extra : List Byte}
    (space : resume.length+batch.length = 53) (hb : 1529+rest.length < 2^32)
    (l : Fin 4) (hl : l.val < 3) :
    ∃ entry : Word, CodeAt (Link.lowerImage resume batch main fail win rest extra)
      entry (Fold91.Trace.Compact.leafCode l) :=
  ⟨_,(Link.lower_link resume batch main fail win rest extra space hb).1.fold l⟩
end ShrincsGolfCandidate.S2769.Machine
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Link
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Fold91
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
proof_archive 1980 "pVXNbhs3EL7nKQYoYKyaBSEpRtG4cYPadYsA/oMd5GIYC2o1q2W9u1RIrmTViNFj8hS5FGj7BL33UfQk/YYruZadHprahkRyhvPN981wHEq2jms6tHN23wVVsS4yx6F1Dd2YmnboVa0n/I5uKqx/MA1tYx0cM1UFeZfT2AdYjnV494Twc+OxO9J5aRo+DzrI1dzi7NDAUdwoKXPZd4hk6h5OJHqlZrqiF/SsFyMlfqpzxvl5/F5hRWeJB/gXVIZjqnA0lYhe4WuXCluND5rgFrB0gWo75mifcDjjCanrrz/pV8LpR26QVEUPKSY+aBdOCphApyp61KekaBvK8Lv7LfV75Hu0EwOdm/oMFsjnKTnVxvH4DTtTLNQxz8/sXJXhEDof3YNBzEJXnsElee3AV+3bGryDmlbaNKfOQIKKEmfnzwdIWHnzM+Mz8NTTUxp2DIgko0ALupKcQifIPd4D2traotvb28EXX23T8v1vtFADFL2ZhBKez1ZHQ6wvLmWzCgtxlu9/ISPVSekYekIkiLJnwhvOlS1QWELEBFI9HW5/aXogIqGB/D2u9bG/H22vLQp2fi3AIylDTAQ5+1PHnt2Mx7QpS17ZEeQNG2GPuD54e9IGb1DwZMLNmW4m3LXNyleUof8isR6Pafnx92E6TPtpf/nxD9rZpdECmKWeMY1s24zRN7ETafnhVxr0h9vik5w79dpOD1DtDDE9yFXK+MPQU0M1uLuvmyvx3szIm8CeylyJee06dfzYk5vALosdnlRilucQnKzWDXXilGkclbBEtGmOiBUHmomXV57D6f5DTXKMhe5hROzJ7P+9DYGKZdpEwbiZcYZCwbFcYzncfMTTurFptFtkMqHAUI/2RHkvfLtBIXNBBacbD5+uLivCrqjAfjVUSjun2eYk+DQS2BTO1iTaytTJlUwMwZN4kxniuTldxICf9WapU2SA9efcH6ALydY80ZeSCheYuGi6OHs6pyyUUFbaBpL2lOyyzjDTjl5mcs1gAlpq48hAm2cpPqYpJkJq25A6a4NPR23hU4fHmNZcp2CPV5BmqwVl/6Dj7iAdwFRxBmt6LmCYDvIfJSoo35W0h0jYUgIG3oAztd40E5r20pfZA3AcrP+ABqy//qS8jO+6/bfBthuT6uojeUcHARtzjtHQu/xGEuhi8TUUJ6GorpinD1oLjO41snDa3N6l1IURI16ai1YBls1DB402FweIGdedXXQg21QLuji45nzf+iCzJ73b1Fd4xj8dvEXysepP/gY="
end ShrincsGolfCandidate.S2769.Machine.Survive.Link
namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv Survive Sr.UO Sr.UO.Retry
namespace Survive.Link
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
proof_archive 723 "fVJNa8JAEL3nVwz0ElFCqqUfAQ9VKhQ8FFrag4is2dEs7EfY3VTz7zubKDZVm8uGmXnvzbwZjhtw7Bv5zEjuILboPGQwF/TEE+E/MYfRsNeDbBwBhKKn2+TDshyTjaxcMTUcod+HeJHuU/oe0/uHm9FwGWKBqxf5Ao1F1aqsJOqtL/7TIRmA+FdPDU1yAI5hCC3zMZKNYV0TyAlVgtGyhsUJPLjc8SDoHghWrCxR804oN9p1AlrIJWkYhVsW8aNnr4ptsZmlUghr5vPi4kyxYkLDhgkJO/rJ4JRsp73qRox7b9kxNak9HjYhzQ5tq9+R7yqd2QgN32mCF+1tDbEkhRnV3xE7fBnLg6sd66ZGlSz3SYMCGTlvq9xXFuE9RJ6pb6EI3LQUWN6sKYMaWetgHrqlGirZFWiRBmh2QXVhHW0m3Y/ofq7cGCG40XgOyOHP5UU/"
variable (resume batch : List (BitVec 32)) (main fail win : BitVec 32)
    (rest : List (BitVec 32)) (extra : List Byte)
theorem saved_size (space : resume.length+batch.length = 53) :
    (savedImage resume batch main fail win rest extra).byteSize =
      134624 + 4*rest.length + extra.length := by
  rw [savedImage,lower_size _ _ _ _ _ _ _ space,saved_length]; omega
theorem saved_valid (space : resume.length+batch.length = 53)
    (he : extra.length ≤ 63776) (ha : extra.length % 16 = 0)
    (hb : 134624 + 4*rest.length + extra.length < MAX_PROGRAM_BYTES) :
    (savedImage resume batch main fail win rest extra).Valid ⟨2753⟩ layout69 := by
  apply lower_valid _ _ _ _ _ _ _ space he ha
  rw [saved_length]; omega
theorem saved_link (space : resume.length+batch.length = 53) (hb : 1531+rest.length < 2^32) :
    let im := savedImage resume batch main fail win rest extra
    SavedAt im ∧ (∀ {cl : Prop}, cl → Twins.SearchAt im (fallbackSort offerPre) cl) ∧ Left.Marked im ∧ Guard.Blocks im ∧
    CodeAt im 0x2414 Guard.pickCode ∧ CodeAt im Sr.UO.startPC [main] ∧
    CodeAt im outPC [fail] ∧ CodeAt im 0x26d0 [win] ∧ CodeAt im 0x3010 rest := by
  obtain ⟨lower,search,mark,guard,pick,enter,stop,ok,code⟩ :=
    lower_link resume batch main fail win (savedFolds rest) extra space
      (by rw [saved_length]; omega)
  unfold savedFolds at code
  obtain ⟨flush,q⟩ := Fold91.split_code code
  obtain ⟨done,tail⟩ := Fold91.split_code q
  exact ⟨⟨lower,flush,done⟩,search,mark,guard,pick,enter,stop,ok,tail⟩
end Survive.Link
variable {resume batch : List (BitVec 32)} {main fail win : BitVec 32}
    {rest : List (BitVec 32)} {extra : List Byte}
theorem sign_saved_code (space : resume.length+batch.length = 53)
    (hb : 1531+rest.length < 2^32) (l : Fin 4) :
    ∃ entry : Word, CodeAt (Link.savedImage resume batch main fail win rest extra)
      entry (Fold91.Trace.Compact.leafCode l) :=
  ⟨_,(Link.saved_link resume batch main fail win rest extra space hb).1.fold l⟩
theorem sign_top_flush (space : resume.length+batch.length = 53)
    (hb : 1531+rest.length < 2^32) :
    ∃ entry : Word, CodeAt (Link.savedImage resume batch main fail win rest extra)
      entry Fold91.Trace.flushCode :=
  ⟨_,(Link.saved_link resume batch main fail win rest extra space hb).1.flush⟩
end ShrincsGolfCandidate.S2769.Machine
namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.Lower
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2769.Scheme
open Survive Survive.Link Packed
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
abbrev W := BitVec.ofNat 64
def callCode : List (BitVec 32) := [
  0x00005db7#32,0x900d8d93#32,0x00d00f93#32,0x00adb023#32,
  0x00bdb423#32,0x020db823#32,0x020dbc23#32,0x07cdb023#32,
  0x07ddb423#32,0x07edb823#32,0x07fdbc23#32,0xe18ff06f#32]
shrincs_block callBlock := symRun { noAlias := true } callCode 0x3090#64 12
proof_archive 1146 "lVJNb9NAEL3zK+Zol2iFLQ6FElAgFRxaUuVDOaDW2tiT2MJf7K7TRlUljuUXcOwFCfgd/JP8Et7aTmkSJMTF3tl5M/vmvdFGVaGpFNOZVJwbcjQ9p1MZxknOIyMNu+RMcDUpXXzPVFHSZcyKHxHFLCNWuNViwWbICxJX3hPq0pScce9t8C6YDsYjekwTsaID8i8O63M6rwPPd9HDKOadDl7dYSJsCohQKrXahviHLSRUAGRsZCSN3ME8azEZIDKKLE8EuBwOgtPjcQ9cPP/wANwAUAXSo0otkyWLYWHb9QxpS1DOUtYPsv0mN+2Xol/JVLSA+9jSeS0119VhmpRWzyQSb3AUJwUki5AyMReKs1Z1MVcyY7rWZHbUv6HrRn0clKVxkmiY9F4a+vWV8HNv8AyRY59pLdQ0gWmZ7cTZ8adBZXQSMaEc/ZGZIbO+/UwK31tcd0gJn9Zfvu0PAc/r9nvSGNR+/39NmrJdOTB0l2bWh1gumT4yl+RYP6eFikA4rs97zSxjKUxhVWh5wi+7ApibJKzWfwK8YH/OvMoxeKyo+5IGSiS5IgeK2CsXKydzDRKuXU3Fc7hA67sfqggag0qBRcm2m+wUO7MVRRxCcNftvAo6jTv1SMFWssWXwu6I8Dr/xvjru59ol+QGLBKKk41gsZ2uDtUlfbgXKuV8YWItfOGdExYm3uB1JtP0r5K+IJ8uyH/aGNLyaPs+4GfD2TIo5pA+qA3AOUhNnSwyXkj3/GhzQDlfydBgjHYvau6/AQ=="
variable {im : Image} {s t : MachineState} {J : Job}
proof_archive 3634 "pVbbbhs3EH3PV8yjFBMLSRGc1ElaxE0C1EmbwK7qB8NYULtcLe29heTaktMABQoE7VvRH8hLgaZf0Pd+ir+kh9zVXhwrTlpDlpbkzHDm8MzhmljkSqQU8CTxVZnRIA5oh77OQ/HIkExptLwz+mLk1u3kkAaFNdAefh7Wq8NbhL/XM8zPijf0OsPDd9y8oQHH00uuRGZI0wzOWZk674Uw+2JBHvwR5pCyIe24KJe//EyG0YERhbb7axpP7Mdg5U8y620n2+HUzSCKfqmEFupMhHTkLSd3GaKOj+HpfFxUom9F+uTVi9JoGQo6Gsx22Wx3azy5N2wM6UUUCfVULmnW8yznGI6RgsvTWVZTkyr1g2ffvPSf0c5Dmq/gEvMzQRZJTOhVul9mvs7LLHQQ7iZ5cEqAWBMKGTgHIi3TgvIsWdHRvtBlYrx8nsiFZo2LhwrZCzvpYerYAp4IgySwSc/IM/mB4UaQXqdi8b6h+HXqRDIzKqeCYjdy/kl+jggFAuNI6QHNdgHBe6oC0OWvfzRrCBOTT4PnUhsvFakf5Jn2tUgi8ryKI+qcjnSMiIY2Jo5cSEUJq6Go59nBKnUP6wkfFEJdDBs9OeOJL175eeRn4rhTyOkZxeIqxH1Qe8lWoyw3vp3JZMJy5Uc80eKYUGAdSwVcC40RnUsT21x//Mg/Pbj/ZZ2OeOUGupxrA5DxXFOsk92jMFSeQEFuRwu+dVHiTKh2GIoAJwnnfG64BCffvVc5M3zOgkQWl+/+smfBvUjx1BIAPKu2OMLJHz4uvMclT1C04buoxLFJiUhmwgYyDORl9gAaxFWvx2xNmnyWMlhzLxY8FIpxzyghnJ/9517AlVrh124TcsPxyFEb6yfKHAJQBeuF8S1TC5LMitL8DzXqS8+e9zHx2fOy2knl5xomz4EFV/t2sOeFpOErstCuAJCFCJ/YgVvBt12p3XXRjz+pwz9FAAtPf3W8Xg4ddnWMSCqwo2e47ewG1nBeBqdo/PEQERN+1fBuEzBIUADSrINeCNBvB437E0lGY9e2ki7f/o7vBzS5bV3OZQg2Y25NSq/qMBpgb22JYLlJcmsyxe5A20nhRqs7k8rqPwr7p8v29+cy0943ji97HTVre6OidGHYwli5YJFcstyKvWb6VBa6bpjmDgTpkA23tFyr6NwauAOwWt6IK/hCA1lddzgRGePxCqKYXjYGsX1cwmB7usaFUPsawl1pfhCBl0dWTrenfUCXDk/96catrPOigLag9EaE52e+c/SddFvlTIzTiTKL8gTEXse6T3kqFnx43MqoVZFm/bg2aICCotwMyeeV/hmFV2XbY5GErUeupkour5O5oiIExvh85TP3sbKEoe1rT8sLUU9Z1gwWxt5wbcwhWpdnmnTRY1QlaxutnVRuXHUKsHnZtn2VktVLon/+rq8XVJyg6PaM7VFYGFiDx71uQBydWPLAWLhQaZIb3YlxbdiwuamaXZrY4+1u8HbP6WjzpkYWN23ZtnGAK0exCxbX/eoinORY7No7FsbyQ9ZV/dCwtZs9zPtZsma+X1XVBS2LguoWVHgrkwvcmpU8sC6TqnydH+rrnEssWyy8NA/LpNRdsyaFDYdW3wXX+0w3OSkeymUXa7ydxQmdUHzSwncqREGDsJUt+xi6W2O83XZvt3+h/qNlOB2NRlt3J7eTCLfE7ZPh1iGF/eb9mF0rWFclqzqsQ3b59jfqtr+PVwq2Ucu6ytVqV0exuuxashW7qJnlWh97XwuOsBYOoavq0nuRO2R1okjRt/eve6Gr3iCrw7AaU/c0lMVFvHddw6/qxT4V16sXN6hAdT0etv04mV7fp3cmHzK9StS9Pazj/gs="
end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.Lower
namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.Lower
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2769.Scheme
open Survive Survive.Link Packed
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
proof_archive 3535 "lVfNbttGEL77KeZigIxYVaIMWbWrAHHroAXiBLCDAoEhECtxZRKmSZa7li05ORUoklveIJcCbZ+g9z6KnqQzu1xxKVK1A0HC/sz/fDszCvkcpll2LeBoDBdc3uZd2kIPOh1wrIP+9oFPB9Z+4Lp7IUrL5nPBJTgJHMHLOIUDFxevmSQFN0zOIki6C5bAXSyjPYD3qGr8HH/eowpcDA99XPq07A97dBzQ2vcPfSWehWFRFz6G8zfBxemL8x9+Cl7CNzDoD4bQMXYkezLiWcFvtJtBwtMrGSG72nbL7VhzoazpEo0S8U0OWZos4VKRea9iIUvagOU5T0Ovcr2UOTmGYl6pI0MDjEvNVpQN2oUE9mGEenuw/vgn9O7RV/R2/ekPc03H5bIe+MQ1VhP12enZm/N3wcm7t6cXG/uLO7hs2ocX8zgNZkxwgVK/P34OIZ/FId/Li3jBJAdju0jiGYcHBimsdPY+wMO9gCXCBCgWcLKUHM9of8ZmUZzyC4kSPigHHYrvj0yyFxKQi4Fw8YzhIeuk6POKtilu030VAldz5axAlCBHNyyyHIhyKdxKFGpfgaiSdDsV+hA3cSqLDGKI4tJ9O2MkbgIIQXUbsQWH6I7kROCk3446MdozXUJ2w6+YW/KLKLuD0TNzP4a0M3oWgyHz1r9/prh0MUUBEyKbqROlldRZOu9QIr9nM7U0EU4yFvIQHqZZuDQxdU5i+QufwcB3MbT8XhbsieHmeK7obWQMe8ODngm8fbvfH1pRt3LlzLJ0wQv58w274qBMc7QZ+NTVQ3Ddboi0ihN5aX2CcHoSp6tg0HgNRncN4eBo6LtWvlXe0AMUsC27esa2n53qTTcgUT5iuybQ+8imkqFx6y9/BR598kx4wfrL3yTlVZxedxP8wbyV/oo4S4Vy123YZEGqjq4EqxIjgV8VPWScRSzFe9Y5PBj6B53dQbDrISIQnSjV5gUnxc5rKVUeiVlFpeA5PnkqASNwehhhAhxmDO+VFhN+Ea8Iayin0qatqcHPpAx2xf2Ro405nrHUyhE5UnChGsr8LZsmWM2oN2HB5wXZrbYYz3i+JHC5xnhMbWKBXbc9JCVhmKNmF7HRh2U7z7Eh6NLopHRRhcGlUoJJ3qSoFqHguBUIm4w6zldlxGlADVdlJBSFeZ47I+LqCls3cpOvTSHTmdHlrQ6aoIl3r9QK8DR+xe61EBJIdW5KnyrJrcSeVXUTPpdeg2piEMDkCdWXo9aio0KrpwIVHcdMEJ3W7utuoOOaeDdrVhtqjFhXAxJnBgWL9tasZeuWRSiwTelZT57GJpRNA0jF0N9i6FsM3/mjJoO/xeA/pmGwxTCwGEbDgwZD2eLXH3+DW1h4ZZ7HuNmaLlU2Fq6agm4rmSZ2VoBrQ0158u8/ZcfFQn45wTqORtAXK3kLhR3SkjbqPU66Nf/2PTsOHmZUTZH2AFnDpLe7K0U9L+rrcfJpZjQG9VoOvcvJE8zZPDL4n365y1gv8uv2Vo301lt4/FdPrMo2ShDYlBq8oGohVk2LvK1X3RyvvLZ3/0gZqM2JCpIFGVUWhli9xHbfJ8f1AbHSVurI5qjX/L+IYuTWJkh2zVtpnB09Uo2Ox9q62r8yw5gYU9SAWWzmy2LvPw=="
open Survive.Fold91.Trace.TopLoop (Sites)
proof_archive 805 "fVJNb8IwDL33V1japYipSimMFmkHQJqExAEJtB2mHUISaLSWREkY3b+f09LxUW2+2X5+tp/NxQ6c0lOztzCBpbQOwpl0r4JBMujB5BneSUXIbpfE2/FDMngk1WBE4jTOksYj3p5i730EHNlEldOjdYL/x4fG4msGll0Ytop/zxUXEBqB9V0azxMArIU76kgbtTe0hH4fQkaLoq70zosqeBZHG0OZiDZKL5XSEWuyWA0Qtot7dEOGkdUV34kWnzOcpnZypX+5L0ui56fsNRZYZ47MHY2AKY4sS5x+UdK96EFolXGrOQbelOFeCVIloyeCGVZgFPtqH50XUmvBo8XBOlwHW8iy1+ZPuTACh9/hbv5ga/olOHaSJQatoIblGN2c5MFG69qtk3DuzQqEyYP0ovpdmiTOQWJyKyfivJgdXEagFbmGsFx0MIzAn9pjEW1+7aYmTkn7hohwXol7AIP7EyHSH+geOkhSaA+HkLxLNhwP4XxNBJTS2i4ivTxy8AM="
section
variable (resume batch : List (BitVec 32)) (main fail win : BitVec 32)
    (rest : List (BitVec 32)) (extra : List Byte)
def image := savedImage resume batch main fail win (bodyCode rest) (extra ++ books)
theorem length : (bodyCode rest).length = 284+rest.length := by
  simp only [bodyCode,List.length_append,walkBody_length,show hopCode.length = 1 from rfl,
    show Fold91.Trace.TopLoop.code.length = 48 from rfl,show topArgs.length = 3 from rfl,
    show exhausted.length = 2 from rfl,show Setup.program.length = 32 from rfl,
    show callCode.length = 12 from rfl,show Setup.topProgram.length = 43 from rfl]
  omega
theorem size (space : resume.length+batch.length = 53) :
    (image resume batch main fail win rest extra).byteSize = 138896 + 4*rest.length + extra.length := by
  rw [image,saved_size _ _ _ _ _ _ _ space,length,List.length_append,books_length]; omega
theorem valid (space : resume.length+batch.length = 53) (he : extra.length ≤ 60640)
    (ha : extra.length%16 = 0) (hb : 138896 + 4*rest.length + extra.length < MAX_PROGRAM_BYTES) :
    (image resume batch main fail win rest extra).Valid ⟨2753⟩ layout69 := by
  apply saved_valid _ _ _ _ _ _ _ space <;> rw [List.length_append,books_length]
  · omega
  · omega
  rw [length]; omega
theorem linked (space : resume.length+batch.length = 53) (hb : 1815+rest.length < 2^32) :
    let im := image resume batch main fail win rest extra
    (∀ {cl : Prop}, cl → At im (fallbackSort offerPre) cl) ∧ Left.Marked im ∧ Guard.Blocks im ∧ CodeAt im 0x2414 Guard.pickCode ∧
    CodeAt im Sr.UO.startPC [main] ∧ CodeAt im outPC [fail] ∧ CodeAt im 0x26d0 [win] ∧
    CodeAt im 0x3480 rest := by
  obtain ⟨folds,search,mark,guard,pick,enter,stop,ok,code⟩ :=
    saved_link resume batch main fail win (bodyCode rest) (extra ++ books) space (by rw [length]; omega)
  unfold bodyCode at code
  obtain ⟨init,q⟩ := Fold91.split_code code
  obtain ⟨call,q⟩ := Fold91.split_code q
  obtain ⟨cache,q⟩ := Fold91.split_code q
  obtain ⟨args,q⟩ := Fold91.split_code q
  obtain ⟨top,q⟩ := Fold91.split_code q
  obtain ⟨walk,q⟩ := Fold91.split_code q
  obtain ⟨hop,q⟩ := Fold91.split_code q
  obtain ⟨miss,tail⟩ := Fold91.split_code q
  exact ⟨fun cl => ⟨folds,search cl,init,call,cache,args,top,walk,hop,miss⟩,mark,guard,pick,enter,stop,ok,tail⟩
end
open ShrincsGolfCandidate.S2795.Machine.Specs
proof_archive 12744 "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"
open ShrincsGolfCandidate.S2795.Scheme (seqM)
theorem At.sites {im : Image} (h : At im) : Sites im :=
  ⟨Fold91.Trace.Compact.sites h.folds.bank,h.folds.fold 3,h.folds.ret 3,h.folds.flush,h.folds.done⟩
shrincs_block topArgsBlock := symRun {} topArgs 0x3180#64 3
proof_archive 2293 "nVVRb9s2EH7Pr7hHaeUI2Yo9LV0WtGsKFIiTIQ4wFEEgUBJlqZFElaTcGMGAAXvJfkVfNqz7BXvfT8kv2R0lO06QLetsWDKPd8fj3Xff2UIqLWuwqo2FXhi4LmvYgze1WMgf4drg/5lIi7KRcyssirwiRdkLC2Xtg9fSwnB87UNwFY6iwIe9HcDP7c3PYBnMrWwN6oKBEL8W5b+D3TJIB8lC2lO5AH4V4s4P4Iks0xD6tOv8wbbOaEzmDy1JaLaXtH978xO0rFeb4UXbtVK/2NuHZIUHaJnjHeH246eYmVV92jWxUV2TUWJeYF5eViq9hCLlLkkG8AKeMwQwZd2CaqoVnJ9K01WWq6QqF4Ztm3ItDTshORdVdeEznVf3fnnXQAz73wIubj/+sWOHwlxK2caJUpdUDPtIOVD0SliBFfHm0nYtd8qYuU0Kje/i9HJN5rI+fH/SWVNmErzXqsq+HvEzLVLJz1R7pFTLtfpgAAuJ562r+cQJdpPHsrFaQQlFSUn9AOe5ZlA4wQVKCrGUkLjEooWzj50vPubjwSJZxio/Fja2ip4qjytLyYauyTFcmB3OTk7fxi/fnh3OQdje3XNQtVwInw5JC9EspKu8xucNnHvBVbYbBAHDdxLKwGcoGQVBL5rmcpLdyRi9pv06nLp1GOH+BXOp6O8MzyD6ooRvQPMRnvEJ34i3X369t72+cCEw8cMGwT7Pw/EkoAxgsXcGBJ0X4mK4xab4KdZaxhqh8VRbXqcKZUelsYBJe6JNgzQYIGGs0ASqR3Ewp00D6NmgD00HzDu9LJeSn6qsR8QaW1qK7L8gccDTvKQW63nBM/L9DNGJ63fUAPNWaCN5JUU+Q0mq0EFhj8keQemNxpNoMtmdPMM12VhYGbhEww1N/Au5PEoR/598nmyLOwef13fOO+Z/IbPDJjPQH5CFHDkFd72V4bVo4XutMp4bux3po66/IyBhpA9MTZNtm3rUMgnC+DeYTBl4G9L0MCfz16XlDpAY0ZeR7/u0e2SSV2iyD7mojNx2hiUhOh3KFbHpOIq+CnYDFkbBNIqGF1LdQw7+h+RgqZF+TWmloT8uEqLhHsJro0qJTGaAYA0xQOwj5HEaQfFSaDiI6ZSeoroeNhhh2zHTsppJlrJWZKwnYCBdlVhRNqRkGQbAWssESxgemV6yWtZD9JvhiU3Xduuuz7Wo5WczLvpzCSRot8ic2BBeTaMKb6NFg+1CY6vw782skIXMsgqpgqZJH6gLcrDB+1Hcd7PEtasLkPVPdHIQs4MYb9TTXMpJu2/LFieTm019IKg2JAk1//rzPucDyCuRYkEkEiLJfD56qIZdXbxzui5RWik3QLZMxncqW+P1WGUIYkr8xdZJZP5oIDRMSPf5oIjF7Tf/Bg=="
end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.Lower
namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.Lower
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2769.Scheme
open Survive Survive.Link Packed
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open OracleComp ShrincsGolfCandidate.S2795.Machine.Specs
proof_archive 4075 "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"
end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.Lower
