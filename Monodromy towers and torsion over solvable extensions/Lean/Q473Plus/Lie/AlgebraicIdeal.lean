import Q473Plus.Lie.VectorZero
import Q473Plus.Lie.Perfect

namespace Q473Plus.Lie

theorem algebraic_ideal {K V : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (b : V →ₗ[K] V →ₗ[K] V)
    (jac : ∀ x y z, b x (b y z) = b (b x y) z + b y (b x z))
    (x y : V) (hy : y ∈ Submodule.span K (triples b)) :
    b x y ∈ Submodule.span K (triples b) := by
  let W := Submodule.span K (triples b)
  suffices W ≤ W.comap (b x) from this hy
  apply Submodule.span_le.mpr
  rintro z ⟨e,f,H,ef,He,fH,hz⟩
  let B := LinearMap.mk₂ K (fun u v : V × V × V =>
    (b u.1 v.2.1, b u.2.2 v.1, b u.2.1 v.2.2))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  let L : (V × V × V) →ₗ[K] V × V × V :=
    { toFun := fun u => (u.2.2,(2 : K) • u.1,(2 : K) • u.2.1)
      map_add' := by intros; simp [smul_add]
      map_smul' := by
        intro c u
        exact Prod.ext rfl (Prod.ext (smul_comm (2 : K) c u.1) (smul_comm (2 : K) c u.2.1)) }
  let A := (b x).prodMap ((b x).prodMap (b x))
  let F := W.mkQ.prodMap (W.mkQ.prodMap W.mkQ)
  have cov (u : V × V × V) : B (A u) u + B u (A u) - L (A u) = A (B u u - L u) := by
    ext <;> simp [A,B,L,jac x]
  have van (u : V × V × V) (hu : B u u = L u) : F u = 0 := by
    change (b u.1 u.2.1,b u.2.2 u.1,b u.2.1 u.2.2) =
      (u.2.2,(2 : K) • u.1,(2 : K) • u.2.1) at hu
    simp only [Prod.mk.injEq] at hu
    have mem (w : V) (hw : w = u.1 ∨ w = u.2.1 ∨ w = u.2.2) : W.mkQ w = 0 :=
      (Submodule.Quotient.mk_eq_zero W).mpr
        (Submodule.subset_span ⟨u.1,u.2.1,u.2.2,hu.1,hu.2.1,hu.2.2,hw⟩)
    exact Prod.ext (mem _ (.inl rfl))
      (Prod.ext (mem _ (.inr (.inl rfl))) (mem _ (.inr (.inr rfl))))
  have h := vector_zero B L A A cov F van (e,f,H) (by simp [B,L,ef,He,fH])
  change (W.mkQ (b x e),W.mkQ (b x f),W.mkQ (b x H)) = (0,0,0) at h
  simp only [Prod.mk.injEq] at h
  change b x z ∈ W
  apply (Submodule.Quotient.mk_eq_zero W).mp
  rcases hz with rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

end Q473Plus.Lie
