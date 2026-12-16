import Q484.Geometry.Lift

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Division

variable {K Ω : Type} [Field K] [Field Ω] [CharZero Ω]
  {A : AbelianVariety K} (E : VectorExtension A)
  (s : Spec (.of Ω) ⟶ Spec (.of K)) {N : ℕ}

private theorem kernel_division (hN : 0 < N)
    (v : Fin E.degree → Γ((Over.mk s).left, ⊤)) :
    ∃! w : Fin E.degree → Γ((Over.mk s).left, ⊤), N • w = v := by
  let e := Scheme.ΓSpecIso (.of Ω)
  have hn : (N : Ω) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have left : Function.LeftInverse e.inv e.hom :=
    fun a => ConcreteCategory.congr_hom e.hom_inv_id a
  have right : ∀ a : Ω, e.hom (e.inv a) = a :=
    fun a => ConcreteCategory.congr_hom e.inv_hom_id a
  have hinj := left.injective
  refine ⟨fun i => e.inv ((e.hom (v i) : Ω) / N), ?_, ?_⟩
  · funext i
    apply hinj
    rw [Pi.smul_apply, map_nsmul, right]
    exact show (N • ((e.hom (v i) : Ω) / N)) = (e.hom (v i) : Ω) by
      rw [nsmul_eq_mul, mul_comm, div_mul_cancel₀ _ hn]
  · intro w hw
    funext i
    apply hinj
    rw [right, ← hw,
      Pi.smul_apply, map_nsmul]
    exact show (e.hom (w i) : Ω) = (N • (e.hom (w i) : Ω)) / N by
      rw [nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hn]

theorem project_division_injective (hN : 0 < N)
    {Q R : schemePoints E.total (Over.mk s)} (hm : N • Q = N • R)
    (hp : E.project (Over.mk s) Q = E.project (Over.mk s) R) : Q = R := by
  have hk : Q - R ∈ (E.project (Over.mk s)).ker := by
    rw [AddMonoidHom.mem_ker, map_sub, hp, sub_self]
  rw [E.project_kernel] at hk
  obtain ⟨v, hv⟩ := hk
  have hv0 : N • v = 0 := by
    apply E.faithful (Over.mk s)
    rw [map_nsmul, hv, smul_sub, hm, sub_self, map_zero]
  have hz := (kernel_division E s hN 0).unique hv0 (smul_zero N)
  rw [hz, map_zero] at hv
  exact sub_eq_zero.mp hv.symm

variable [IsAlgClosed Ω]

theorem lift_division_unique (hN : 0 < N) (P : schemePoints E.total (Over.mk s))
    (x : schemePoints A.variety (Over.mk s))
    (hx : N • x = E.project (Over.mk s) P) :
    ∃! Q, N • Q = P ∧ E.project (Over.mk s) Q = x := by
  obtain ⟨y, hy⟩ := E.project_surjective s x
  have hk : P - N • y ∈ (E.project (Over.mk s)).ker := by
    rw [AddMonoidHom.mem_ker, map_sub, map_nsmul, hy, hx, sub_self]
  rw [E.project_kernel] at hk
  obtain ⟨v, hv⟩ := hk
  obtain ⟨w, hw, _⟩ := kernel_division E s hN v
  have hzero : E.project (Over.mk s) (E.kernel (Over.mk s) w) = 0 :=
    (E.exactness _ _).mpr ⟨w, rfl⟩
  have hm : N • (E.kernel (Over.mk s) w + y) = P := by
    rw [smul_add, ← map_nsmul, hw, hv, sub_add_cancel]
  have hp : E.project (Over.mk s) (E.kernel (Over.mk s) w + y) = x := by
    rw [map_add, hzero, zero_add, hy]
  exact ⟨_, ⟨hm, hp⟩, fun _ h =>
    project_division_injective E s hN (h.1.trans hm.symm) (h.2.trans hp.symm)⟩

theorem total_nsmul_surjective (hN : 0 < N)
    (h : Function.Surjective (fun x : schemePoints A.variety (Over.mk s) => N • x)) :
    Function.Surjective (fun Q : schemePoints E.total (Over.mk s) => N • Q) := by
  intro P
  obtain ⟨x, hx⟩ := h (E.project _ P)
  obtain ⟨Q, hQ, _⟩ := lift_division_unique E s hN P x hx
  exact ⟨Q, hQ.1⟩

theorem project_restrict {T U : Over (Spec (.of K))} (f : U ⟶ T)
    (Q : schemePoints E.total T) :
    E.project U (restrictPoints E.total f Q) =
      restrictPoints A.variety f (E.project T Q) :=
  congrArg Additive.ofMul (Category.assoc f Q.toMul E.projection)

omit [IsAlgClosed Ω] in
theorem fixed_division_iff (hN : 0 < N) (f : Over.mk s ⟶ Over.mk s)
    (Q : schemePoints E.total (Over.mk s))
    (h : restrictPoints E.total f (N • Q) = N • Q) :
    restrictPoints E.total f Q = Q ↔
      restrictPoints A.variety f (E.project _ Q) = E.project _ Q := by
  rw [← project_restrict]
  exact ⟨fun he => congrArg (E.project _) he, fun he =>
    project_division_injective E s hN (by rw [← map_nsmul, h]) he⟩

end Q484.Division
