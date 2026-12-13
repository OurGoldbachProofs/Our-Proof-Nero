import Finite949
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Enc
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem infinite_members {K : M} (hk : IsInfCardinalM K) : Infinite (members K) := by
  constructor
  intro h
  have fin : (members K).Finite := h
  obtain ⟨B,hB,e⟩ := finite_realize fin
  have he : B = K := extM fun z => Set.ext_iff.mp e z
  have lt := isFiniteM_iff_cardM_mem_omegaM.mp hB
  rw [he,cardM_eq_self hk.1] at lt
  exact mem_irreflM _ (hk.2 _ lt)

#print axioms infinite_members
end E949.Enc
