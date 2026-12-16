import Q473Plus.Lie.TripleSystem
import Q473Plus.Lie.Splitting
import Q473Plus.Lie.AlgebraicLevi
namespace Q473Plus.Lie.Triple
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (b : V →ₗ[K] V →ₗ[K] V)

def linearD (x : Coords V) : Coords V →ₗ[K] Coords V where
  toFun := differential b x
  map_add' := map_add _
  map_smul' := by
    intro a y
    ext <;> simp only [differential, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.smul_fst,
      Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_add, smul_sub, RingHom.id_apply]
    all_goals rw [smul_comm (2 : K) a]

def linearE (x : Coords V) : Coords V →ₗ[K] V where
  toFun := boundary b x
  map_add' := map_add _
  map_smul' := by
    intro a y
    simp [boundary,smul_add]

theorem split_detected (φ : V →ₗ[K] K)
    (detect : ¬ Submodule.span K (triples b) ≤ LinearMap.ker φ)
    (whitehead : ∀ x, residual b x = 0 →
      LinearMap.range (linearD b x) = LinearMap.ker (linearE b x)) :
    ∃ (x : Coords V) (P : Coords V →ₗ[K] Coords V) (Q : V →ₗ[K] Coords V)
      (u v w : K), residual b x = 0 ∧
        (∀ z, differential b x (P z) + Q (boundary b x z) = z) ∧
        φ x.1 * u + φ x.2.1 * v + φ x.2.2 * w = 1 := by
  rw [Submodule.span_le] at detect
  obtain ⟨z,hz,hn⟩ := Set.not_subset.mp detect
  obtain ⟨e,f,h,hef,hhe,hfh,heq⟩ := hz
  have hr : residual b (e,f,h) = 0 := by
    simp [residual,quad,hef,hhe,hfh]
  obtain ⟨P,Q,hPQ⟩ := split_cochains _ _ (whitehead _ hr)
  have split (v : Coords V) :
      differential b (e,f,h) (P v) + Q (boundary b (e,f,h) v) = v :=
    LinearMap.congr_fun hPQ v
  change φ z ≠ 0 at hn
  rcases heq with rfl | rfl | rfl
  · exact ⟨_,P,Q,(φ z)⁻¹,0,0,hr,split,by simp [hn]⟩
  · exact ⟨_,P,Q,0,(φ z)⁻¹,0,hr,split,by simp [hn]⟩
  · exact ⟨_,P,Q,0,0,(φ z)⁻¹,hr,split,by simp [hn]⟩

end Q473Plus.Lie.Triple


