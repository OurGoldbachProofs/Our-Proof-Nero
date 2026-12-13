import EncSyntaxEncode
import EncSyntaxDecode
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Enc
open E949.Iso E949.Syntax949
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem decode_injective {X : Type*} [AddCommGroup X] (A : Presentation M X)
    {S T : M} (hs : S ⊆ₘ A.U) (ht : T ⊆ₘ A.U) (same : decode A S = decode A T) :
    S = T := by
  apply extM
  intro u
  constructor
  · intro h
    obtain ⟨x,rfl⟩ := (A.rep u).mp (hs u h)
    exact (Set.ext_iff.mp same x).mp h
  · intro h
    obtain ⟨x,rfl⟩ := (A.rep u).mp (ht u h)
    exact (Set.ext_iff.mp same x).mpr h

variable {n : ℕ} {D D' : M} {add add' : M → M → M}
    {had : DefFn2 M add} {had' : DefFn2 M add'}

theorem generated_iff_decode (atlas : Atlas D add) (wf : WellFounded (L_ZFC.Mem (M := M)))
    (A : Presentation M (Space n)) (mem : A.U ∈ₘ D) (eq : A.add = add)
    {S : M} (hs : S ⊆ₘ A.U) :
    GeneratedM add had D A.U S ↔ Generated (decode A S) := by
  refine ⟨decode_generated atlas wf A eq,?_⟩
  intro h
  obtain ⟨T,gen,sub,same⟩ := encode_generated had atlas wf A mem eq h
  rwa [← decode_injective A sub hs same]

theorem generated_equiv (atlas : Atlas D add) (atlas' : Atlas D' add')
    (wf : WellFounded (L_ZFC.Mem (M := M)))
    (A B : Presentation M (Space n)) (ha : A.U ∈ₘ D) (hb : B.U ∈ₘ D')
    (ea : A.add = add) (eb : B.add = add')
    {S T : M} (hs : S ⊆ₘ A.U) (ht : T ⊆ₘ B.U) (same : decode A S = decode B T) :
    GeneratedM add had D A.U S ↔ GeneratedM add' had' D' B.U T := by
  rw [generated_iff_decode atlas wf A ha ea hs, generated_iff_decode atlas' wf B hb eb ht, same]

#print axioms generated_equiv
end E949.Enc
