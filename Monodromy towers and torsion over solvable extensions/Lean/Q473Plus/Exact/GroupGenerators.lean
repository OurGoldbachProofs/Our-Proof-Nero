import Q473Plus.Exact.ActualGenerators
open Set Module Matrix Filter
namespace Q473Plus.Exact
open Q473Plus.Cad NormedSpace
variable {m p : ℕ} [Fact p.Prime] (H : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℤ_[p])) [CompactSpace H]
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local instance] cornerModule
theorem group_radical (faltings : CompletelyReducible (transposeDual H)) (ref : FreeLieReferences p) :
    ∃ (P : Module.End ℚ_[p] ((Fin m) → ℚ_[p])) (proj : ∀ x, P (P x) = P x)
      (k : ℕ) (f : Fin k → (Fin m) → ℚ_[p]),
      (∀ g x, P (rationalTranspose H g x) = rationalTranspose H g (P x)) ∧
      (∀ g ∈ ⋂ n, closedLevel H n, ∀ x, rationalTranspose H g (P x) = P x) ∧
      (∀ x, (∀ g ∈ ⋂ n, closedLevel H n, rationalTranspose H g x = x) → P x = x) ∧
      differencesOn (rationalTranspose H) (LinearMap.range (integralInclusion (p := p) (ι := Fin m))) (⋂ n, closedLevel H n) =
        Submodule.span ℤ_[p] (Set.range f) ∧
      ∃ S : Submodule ℚ_[p] (CornerEnd P),
      (∀ x ∈ S, ∀ y ∈ S, x*y-y*x ∈ S) ∧
      S ≤ commSpace (p := p) (A := CornerEnd P) S ∧
      (∃ T : LieSubalgebra ℚ_[p] (Module.End ℚ_[p] (LinearMap.range P)),
        T.toSubmodule = S.map (cornerEval P).toLinearMap ∧ LieAlgebra.HasTrivialRadical ℚ_[p] T) ∧
      ∀ᶠ n in atTop, Submodule.span ℚ_[p]
        ((matrixLog (operator_radius p (CornerEnd P)) ∘ cornerAction H P) '' closedLevel H n) = S ∧
        (integralCoinvariants H n).map integralInclusion =
        Submodule.span ℤ_[p] (Set.range f) ⊔
        actionLattice (Submodule.span ℤ_[p] (cornerLog H P proj '' closedLevel H n))
          (Submodule.map (P.restrictScalars ℤ_[p]) (LinearMap.range (integralInclusion (p := p) (ι := Fin m)))) := by
  exact radical_from_free_lie H
    (fun W : {W // simpleUnder (transposeDual H) ⊤ W} => W.val)
    (fun W => W.property) (simple_cover _ faltings) ref

theorem group_recursion (faltings : CompletelyReducible (rationalAction H)) (ref : FreeLieReferences p) :
    ∃ (P : Module.End ℚ_[p] ((Fin m) → ℚ_[p])) (proj : ∀ x, P (P x) = P x)
      (k : ℕ) (f : Fin k → (Fin m) → ℚ_[p]),
      (∀ g x, P (rationalTranspose H g x) = rationalTranspose H g (P x)) ∧
      (∀ g ∈ ⋂ n, closedLevel H n, ∀ x, rationalTranspose H g (P x) = P x) ∧
      (∀ x, (∀ g ∈ ⋂ n, closedLevel H n, rationalTranspose H g x = x) → P x = x) ∧
      differencesOn (rationalTranspose H) (LinearMap.range (integralInclusion (p := p) (ι := Fin m))) (⋂ n, closedLevel H n) =
        Submodule.span ℤ_[p] (Set.range f) ∧
      ∃ S : Submodule ℚ_[p] (CornerEnd P),
      (∀ x ∈ S, ∀ y ∈ S, x*y-y*x ∈ S) ∧
      S ≤ commSpace (p := p) (A := CornerEnd P) S ∧
      (∃ T : LieSubalgebra ℚ_[p] (Module.End ℚ_[p] (LinearMap.range P)),
        T.toSubmodule = S.map (cornerEval P).toLinearMap ∧ LieAlgebra.HasTrivialRadical ℚ_[p] T) ∧
      ∀ᶠ n in atTop, cornerIntegral H P (n+1) =
        bracketSpan (operatorBracket p (CornerEnd P)) (cornerIntegral H P n) ∧
        Submodule.span ℚ_[p]
        ((matrixLog (operator_radius p (CornerEnd P)) ∘ cornerAction H P) '' closedLevel H n) = S ∧
        (integralCoinvariants H n).map integralInclusion =
        Submodule.span ℤ_[p] (Set.range f) ⊔
        actionLattice (Submodule.span ℤ_[p] (cornerLog H P proj '' closedLevel H n))
          (Submodule.map (P.restrictScalars ℤ_[p]) (LinearMap.range (integralInclusion (p := p) (ι := Fin m)))) := by
  obtain ⟨P,proj,k,f,comm,fixes,fixed,gen,S,lie,perfect,rad,stable⟩ :=
    group_radical H (dual_tate H faltings) ref
  refine ⟨P,proj,k,f,comm,fixes,fixed,gen,S,lie,perfect,rad,?_⟩
  filter_upwards [corner_step H P proj comm fixes ref,stable]
    with n step hn
  exact ⟨step,hn⟩

theorem group_period (faltings : CompletelyReducible (rationalAction H)) (ref : FreeLieReferences p) :
    ∃ (P : Module.End ℚ_[p] ((Fin m) → ℚ_[p])) (proj : ∀ x, P (P x) = P x)
      (k : ℕ) (f : Fin k → (Fin m) → ℚ_[p]),
      (∀ g x, P (rationalTranspose H g x) = rationalTranspose H g (P x)) ∧
      (∀ g ∈ ⋂ n, closedLevel H n, ∀ x, rationalTranspose H g (P x) = P x) ∧
      (∀ x, (∀ g ∈ ⋂ n, closedLevel H n, rationalTranspose H g x = x) → P x = x) ∧
      differencesOn (rationalTranspose H) (LinearMap.range (integralInclusion (p := p) (ι := Fin m))) (⋂ n, closedLevel H n) =
        Submodule.span ℤ_[p] (Set.range f) ∧
      ∃ S : Submodule ℚ_[p] (CornerEnd P),
      (∀ x ∈ S, ∀ y ∈ S, x*y-y*x ∈ S) ∧
      S ≤ commSpace (p := p) (A := CornerEnd P) S ∧
      CornerPeriodic H P S ∧
      ∀ᶠ n in atTop, cornerIntegral H P (n+1) =
        bracketSpan (operatorBracket p (CornerEnd P)) (cornerIntegral H P n) ∧
        Submodule.span ℚ_[p]
        ((matrixLog (operator_radius p (CornerEnd P)) ∘ cornerAction H P) '' closedLevel H n) = S ∧
        (integralCoinvariants H n).map integralInclusion =
        Submodule.span ℤ_[p] (Set.range f) ⊔
        actionLattice ((cornerIntegral H P n).map (cornerExtension P proj))
          (Submodule.map (P.restrictScalars ℤ_[p]) (LinearMap.range (integralInclusion (p := p) (ι := Fin m)))) := by
  obtain ⟨P,proj,k,f,comm,fixes,fixed,gen,S,lie,perfect,rad,stable⟩ :=
    group_recursion H faltings ref
  refine ⟨P,proj,k,f,comm,fixes,fixed,gen,S,lie,perfect,?_,?_⟩
  · exact corner_period H P proj comm fixes ref S rad
      (stable.mono fun _ h => h.2.1)
  filter_upwards [stable] with n hn
  rw [corner_image]
  exact hn

theorem group_presentation (faltings : CompletelyReducible (rationalAction H)) (ref : FreeLieReferences p) :
    ∃ (P : Module.End ℚ_[p] ((Fin m) → ℚ_[p])) (proj : ∀ x, P (P x) = P x)
      (k : ℕ) (f : Fin k → (Fin m) → ℚ_[p]),
      (∀ g x, P (rationalTranspose H g x) = rationalTranspose H g (P x)) ∧
      (∀ g ∈ ⋂ n, closedLevel H n, ∀ x, rationalTranspose H g (P x) = P x) ∧
      (∀ x, (∀ g ∈ ⋂ n, closedLevel H n, rationalTranspose H g x = x) → P x = x) ∧
      differencesOn (rationalTranspose H) (LinearMap.range (integralInclusion (p := p) (ι := Fin m))) (⋂ n, closedLevel H n) =
        Submodule.span ℤ_[p] (Set.range f) ∧
      ∃ S : Submodule ℚ_[p] (CornerEnd P),
      (∀ x ∈ S, ∀ y ∈ S, x*y-y*x ∈ S) ∧
      S ≤ commSpace (p := p) (A := CornerEnd P) S ∧
      CornerPresentation H P S ∧
      ∀ᶠ n in atTop, cornerIntegral H P (n+1) =
        bracketSpan (operatorBracket p (CornerEnd P)) (cornerIntegral H P n) ∧
        Submodule.span ℚ_[p]
        ((matrixLog (operator_radius p (CornerEnd P)) ∘ cornerAction H P) '' closedLevel H n) = S ∧
        (integralCoinvariants H n).map integralInclusion =
        Submodule.span ℤ_[p] (Set.range f) ⊔
        actionLattice ((cornerIntegral H P n).map (cornerExtension P proj))
          (Submodule.map (P.restrictScalars ℤ_[p]) (LinearMap.range (integralInclusion (p := p) (ι := Fin m)))) := by
  obtain ⟨P,proj,k,f,comm,fixes,fixed,gen,S,lie,perfect,rad,stable⟩ :=
    group_period H faltings ref
  refine ⟨P,proj,k,f,comm,fixes,fixed,gen,S,lie,perfect,?_,?_⟩
  · exact corner_presentation H P proj comm fixes S rad
      (stable.mono fun _ h => h.2.1)
  exact stable

theorem group_generators (faltings : CompletelyReducible (rationalAction H)) (ref : FreeLieReferences p) :
    ∃ (P : Module.End ℚ_[p] ((Fin m) → ℚ_[p])) (proj : ∀ x, P (P x) = P x)
      (k : ℕ) (f : Fin k → (Fin m) → ℚ_[p]),
      (∀ g x, P (rationalTranspose H g x) = rationalTranspose H g (P x)) ∧
      (∀ g ∈ ⋂ n, closedLevel H n, ∀ x, rationalTranspose H g (P x) = P x) ∧
      (∀ x, (∀ g ∈ ⋂ n, closedLevel H n, rationalTranspose H g x = x) → P x = x) ∧
      differencesOn (rationalTranspose H) (LinearMap.range (integralInclusion (p := p) (ι := Fin m))) (⋂ n, closedLevel H n) =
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
        ∀ᶠ n in atTop, (integralCoinvariants H n).map integralInclusion =
          Submodule.span ℤ_[p] (Set.range fun j => ∑ l,
            (p : ℚ_[p]) ^ D n l • phaseVectors P T f w (u n) j l) := by
  obtain ⟨P,proj,k,f,comm,fixes,fixed,gen,S,_,_,pres,stable⟩ :=
    group_presentation H faltings ref
  obtain ⟨T,semi,fin,B,J,fb,fj,u,w,D,q,hq,cycle,span,logs,rate⟩ :=
    phase_operators H P proj S pres
  obtain ⟨r,c,zero,pos,nn,per,depth⟩ := phase_rates P T q D rate
  refine ⟨P,proj,k,f,comm,fixes,fixed,gen,T,semi,fin,B,J,fb,fj,u,w,
    fun n j => j.elim 0 (D n),q,r,c,hq,cycle,span,zero,pos,nn,per,depth,?_⟩
  exact phase_generators H P T f w proj u D logs
    (stable.mono fun _ h => h.2.2)

end Q473Plus.Exact
