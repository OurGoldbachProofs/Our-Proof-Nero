import Q473Plus.Exact.PhaseGenerators
open Set Module Matrix Filter
namespace Q473Plus.Exact
open Q473.Main Q473.PrimeBridge Q473.Variety Q473.ModelBridge Q473Plus.Cad NormedSpace
variable {dimA d : ℕ} (analytic : GeometricUniformisation) (p : ℕ) [Fact p.Prime] (i : Member dimA d)
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local instance] cornerModule
theorem actual_generators (faltings : TateSemisimplicity) (ref : FreeLieReferences p) :
    ∃ (P : Module.End ℚ_[p] ((Fin (2*dimA)) → ℚ_[p])) (proj : ∀ x, P (P x) = P x)
      (k : ℕ) (f : Fin k → (Fin (2*dimA)) → ℚ_[p]),
      (∀ g x, P (rationalTranspose (actualImage analytic p i) g x) = rationalTranspose (actualImage analytic p i) g (P x)) ∧
      (∀ g ∈ ⋂ n, closedLevel (actualImage analytic p i) n, ∀ x, rationalTranspose (actualImage analytic p i) g (P x) = P x) ∧
      (∀ x, (∀ g ∈ ⋂ n, closedLevel (actualImage analytic p i) n, rationalTranspose (actualImage analytic p i) g x = x) → P x = x) ∧
      differencesOn (rationalTranspose (actualImage analytic p i)) (LinearMap.range (integralInclusion (p := p) (ι := Fin (2*dimA)))) (⋂ n, closedLevel (actualImage analytic p i) n) =
        Submodule.span ℤ_[p] (Set.range f) ∧
      ∃ (T : LieSubalgebra ℚ_[p] (Module.End ℚ_[p] (LinearMap.range P)))
        (_semi : LieAlgebra.IsSemisimple ℚ_[p] T) (_fin : Fintype (SimpleIndex ℚ_[p] T))
        (B J : Type) (_ : Finite B) (_ : Fintype J) (u : ℕ → B) (w : B → J → T)
        (D : ℕ → Option (SimpleIndex ℚ_[p] T) → ℤ) (q : ℕ)
        (r : Option (SimpleIndex ℚ_[p] T) → ℚ) (c : Option (SimpleIndex ℚ_[p] T) → ℕ → ℚ),
        0 < q ∧ (∀ᶠ n in atTop, u (n+q) = u n) ∧
        (∀ s, Submodule.span ℚ_[p] (Set.range (w s)) = ⊤) ∧
        r none = 0 ∧ (∀ j, 0 < r (some j)) ∧ (∀ j, 0 ≤ r j) ∧
        (∀ j, Function.Periodic (c j) q) ∧
        (∀ j, ∀ᶠ n in atTop, (D n j : ℚ) = r j * 2^n + c j n) ∧
        ∀ᶠ n in atTop, (integralCoinvariants (actualImage analytic p i) n).map integralInclusion =
          Submodule.span ℤ_[p] (Set.range fun j => ∑ l,
            (p : ℚ_[p]) ^ D n l • phaseVectors P T f w (u n) j l) := by
  obtain ⟨P,proj,k,f,comm,fixes,fixed,gen,S,_,_,pres,stable⟩ :=
    actual_presentation analytic p i faltings ref
  obtain ⟨T,semi,fin,B,J,fb,fj,u,w,D,q,hq,cycle,span,logs,rate⟩ :=
    phase_operators (actualImage analytic p i) P proj S pres
  obtain ⟨r,c,zero,pos,nn,per,depth⟩ := phase_rates P T q D rate
  refine ⟨P,proj,k,f,comm,fixes,fixed,gen,T,semi,fin,B,J,fb,fj,u,w,
    fun n j => j.elim 0 (D n),q,r,c,hq,cycle,span,zero,pos,nn,per,depth,?_⟩
  exact phase_generators (actualImage analytic p i) P T f w proj u D logs
    (stable.mono fun _ h => h.2.2)
end Q473Plus.Exact
