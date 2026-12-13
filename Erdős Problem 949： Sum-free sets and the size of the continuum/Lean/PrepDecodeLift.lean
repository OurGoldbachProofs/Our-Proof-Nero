import PrepTowerExt
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.PrepTower
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
variable (P : ForcingPoset M) {G : Set M} (hG : IsGenericFilter P G) {F : M}
theorem Tower.ext_large (t : Tower F) (pres : IsCardinalM (embedG P hG (index M))) :
    ∀ i, i ∈ₘ index (ForcingExt P hG) →
      index (ForcingExt P hG) ⊆ₘ (embedG P hG (θseq F) ⬝ₘ i) := by
  rw [← index_abs P hG pres]
  intro j hj
  obtain ⟨i,hi,rfl⟩ := (mem_embedG_iff P hG _ _).mp hj
  rw [embedG_appM P hG t.seq_func hi,embedG_subM,seq_app _ hi]
  exact succ_sub omegaM_isCardinal (thetaCard _) (omega_lt_theta _)

#print axioms Tower.ext_large
end E949.PrepTower
