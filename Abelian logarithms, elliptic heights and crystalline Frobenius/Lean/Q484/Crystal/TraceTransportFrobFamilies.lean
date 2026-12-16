import Q484.Crystal.TraceTransportInfinitySmooth

namespace Q484.Crystal
open WeierstrassCurve
variable {A : Type*} [CommRing A] (I : Ideal A)

abbrev TraceFrobPoints (F : A → A → Prop) (q : ℕ) (x y : A) :=
  {v : A × A // F v.1 v.2 ∧
    Ideal.Quotient.mk I v.1 = Ideal.Quotient.mk I (x^q) ∧
    Ideal.Quotient.mk I v.2 = Ideal.Quotient.mk I (y^q)}

abbrev TraceFrobAffine (W : WeierstrassCurve.Affine A) :=
  TraceFrobPoints I W.Equation

abbrev TraceFrobInfinity (W : WeierstrassCurve.Affine A) :=
  TraceFrobPoints I (fun t z => pdInfinityEq W t z = 0)

private theorem trace_frob_points (F : A → A → Prop) (D E : A → A → A)
    (q : ℕ) (x y : A)
    (lift : ∃ u v, Ideal.Quotient.mk I u = Ideal.Quotient.mk I (x^q) ∧
      Ideal.Quotient.mk I v = Ideal.Quotient.mk I (y^q) ∧ F u v)
    (smooth : ∀ u v, F u v → IsCoprime (D u v) (E u v)) :
    let L := TraceFrobPoints I F q x y
    Nonempty L ∧ (∀ i j : L, i.val.1-j.val.1 ∈ I) ∧ (∀ i j : L, i.val.2-j.val.2 ∈ I) ∧
    (∀ i : L, F i.val.1 i.val.2) ∧
    ∃ a b : L → A, ∀ i, a i*D i.val.1 i.val.2 + b i*E i.val.1 i.val.2 = 1 := by
  intro L
  obtain ⟨u,v,hu,hv,h⟩ := lift
  refine ⟨⟨⟨(u,v),h,hu,hv⟩⟩,fun i j => Ideal.Quotient.eq.mp
    (i.property.2.1.trans j.property.2.1.symm),fun i j => Ideal.Quotient.eq.mp
    (i.property.2.2.trans j.property.2.2.symm),fun i => i.property.1,?_⟩
  have hs : ∀ i : L, ∃ a b : A, a*D i.val.1 i.val.2 + b*E i.val.1 i.val.2 = 1 :=
    fun i => smooth _ _ i.property.1
  choose a b hab using hs
  exact ⟨a,b,hab⟩

private theorem trace_frob_mk (p r : ℕ) [Fact p.Prime] [CharP (A ⧸ I) p] (a : A) :
    ((iterateFrobenius (A ⧸ I) p r).comp (Ideal.Quotient.mk I)) a =
      Ideal.Quotient.mk I (a^(p^r)) := by
  rw [RingHom.comp_apply,iterateFrobenius_def,map_pow]

theorem trace_transport_frob_coeffs (W W' : WeierstrassCurve.Affine A)
    (p r : ℕ) [Fact p.Prime] [CharP (A ⧸ I) p]
    (h₁ : W'.a₁-W.a₁^(p^r) ∈ I) (h₂ : W'.a₂-W.a₂^(p^r) ∈ I)
    (h₃ : W'.a₃-W.a₃^(p^r) ∈ I) (h₄ : W'.a₄-W.a₄^(p^r) ∈ I)
    (h₆ : W'.a₆-W.a₆^(p^r) ∈ I) :
    W'.map (Ideal.Quotient.mk I) =
      W.map ((iterateFrobenius (A ⧸ I) p r).comp (Ideal.Quotient.mk I)) := by
  rw [WeierstrassCurve.ext_iff]
  simp only [Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,trace_frob_mk I p r]
  exact ⟨Ideal.Quotient.eq.mpr h₁,Ideal.Quotient.eq.mpr h₂,Ideal.Quotient.eq.mpr h₃,
    Ideal.Quotient.eq.mpr h₄,Ideal.Quotient.eq.mpr h₆⟩

theorem trace_transport_frob_affine (nil : ∀ a ∈ I, IsNilpotent a)
    (W W' : WeierstrassCurve.Affine A) [W.IsElliptic] [W'.IsElliptic]
    (p r : ℕ) [Fact p.Prime] [CharP (A ⧸ I) p]
    (hw : W'.map (Ideal.Quotient.mk I) =
      W.map ((iterateFrobenius (A ⧸ I) p r).comp (Ideal.Quotient.mk I)))
    (x y : A) (eq : W.Equation x y) :
    let L := TraceFrobAffine I W' (p^r) x y
    Nonempty L ∧ (∀ i j : L, i.val.1-j.val.1 ∈ I) ∧ (∀ i j : L, i.val.2-j.val.2 ∈ I) ∧
    (∀ i : L, W'.Equation i.val.1 i.val.2) ∧
    ∃ a b : L → A, ∀ i, a i*(W'.a₁*i.val.2-(3*i.val.1^2+2*W'.a₂*i.val.1+W'.a₄))+
      b i*(2*i.val.2+W'.a₁*i.val.1+W'.a₃) = 1 :=
  trace_frob_points I W'.Equation (fun u v => W'.a₁*v-(3*u^2+2*W'.a₂*u+W'.a₄))
    (fun u v => 2*v+W'.a₁*u+W'.a₃) (p^r) x y
    (trace_transport_newton_pow I nil W W' (p^r) _ (trace_frob_mk I p r) hw x y eq)
    (fun _ _ h => smooth_partials_coprime W' h)

theorem trace_transport_frob_infinity (nil : ∀ a ∈ I, IsNilpotent a)
    (W W' : WeierstrassCurve.Affine A) [W.IsElliptic] [W'.IsElliptic]
    (p r : ℕ) [Fact p.Prime] [CharP (A ⧸ I) p]
    (hw : W'.map (Ideal.Quotient.mk I) =
      W.map ((iterateFrobenius (A ⧸ I) p r).comp (Ideal.Quotient.mk I)))
    (t z : A) (eq : pdInfinityEq W t z = 0) :
    let M := TraceFrobInfinity I W' (p^r) t z
    Nonempty M ∧ (∀ i j : M, i.val.1-j.val.1 ∈ I) ∧ (∀ i j : M, i.val.2-j.val.2 ∈ I) ∧
    (∀ i : M, pdInfinityEq W' i.val.1 i.val.2 = 0) ∧
    ∃ c e : M → A, ∀ i, c i*pdInfinityFx W' i.val.1 i.val.2+
      e i*pdInfinityFz W' i.val.1 i.val.2 = 1 :=
  trace_frob_points I (fun u v => pdInfinityEq W' u v = 0) (pdInfinityFx W') (pdInfinityFz W')
    (p^r) t z (trace_transport_newton_inf_pow_full I nil W W' (p^r) _ (trace_frob_mk I p r)
      hw t z eq) (trace_transport_inf_smooth W')

theorem trace_transport_frob_infinity_base {R : Type*} [CommRing R] [Algebra R A]
    (nil : ∀ a ∈ I, IsNilpotent a) (W : WeierstrassCurve.Affine A)
    (W₀ : WeierstrassCurve.Affine R) [W.IsElliptic] [W₀.IsElliptic]
    (p r : ℕ) [Fact p.Prime] [CharP (A ⧸ I) p]
    (hw : (W₀.map (algebraMap R A)).map (Ideal.Quotient.mk I) =
      W.map ((iterateFrobenius (A ⧸ I) p r).comp (Ideal.Quotient.mk I)))
    (t z : A) (eq : pdInfinityEq W t z = 0) :
    let M := TraceFrobInfinity I (W₀.map (algebraMap R A)) (p^r) t z
    Nonempty M ∧ (∀ i j : M, i.val.1-j.val.1 ∈ I) ∧ (∀ i j : M, i.val.2-j.val.2 ∈ I) ∧
    (∀ i : M, pdInfinityEq W₀ i.val.1 i.val.2 = 0) ∧
    ∃ c e : M → A, ∀ i, c i*pdInfinityFx W₀ i.val.1 i.val.2+
      e i*pdInfinityFz W₀ i.val.1 i.val.2 = 1 := by
  obtain ⟨ne,hx,hz,base,c,e,bez⟩ :=
    trace_transport_frob_infinity I nil W (W₀.map (algebraMap R A)) p r hw t z eq
  refine ⟨ne,hx,hz,fun i => ?_,c,e,fun i => ?_⟩
  · simpa only [pdInfinityEq,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,
      Algebra.algebraMap_self_apply] using base i
  · simpa only [pdInfinityFx,pdInfinityFz,Affine.map,map_a₁,map_a₂,map_a₃,map_a₄,map_a₆,
      Algebra.algebraMap_self_apply] using bez i

end Q484.Crystal
