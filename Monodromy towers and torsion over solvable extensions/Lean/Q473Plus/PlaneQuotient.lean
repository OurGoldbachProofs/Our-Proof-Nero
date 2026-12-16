import Q473Plus.GroundQuotient
import Q473Plus.Exact.RealizationQuotient

namespace Q473Plus
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Exact.Words

variable {K : Type} [Field K] [NumberField K] {p n : ℕ} [Fact p.Prime]

theorem plane_quotient (quotients : HasFiniteQuotients) (A : AbelianVariety K)
    (first last middle : Fin n) (hm : middle ≠ last)
    (e : killedBy A.Points p 1 ≃+ Module.Dual (ZMod p) ((Fin n → ZMod p) × (Fin n → ZMod p)))
    (triv : ∀ g : Gal K, ∀ x : killedBy A.Points p 1, g • x.val = x.val)
    (away : ∀ l : ℕ, l.Prime → l ≠ p → ∀ x : SolTorsion A, l • x = 0 → x = 0) :
    ∃ (B : AbelianVariety K) (f : GroundMap A B) (u : GroundMap B A),
      B.dim = A.dim ∧ Function.Surjective f.pts ∧
      (∀ x, u.pts (f.pts x) = p • x) ∧ (∀ y, f.pts (u.pts y) = p • y) ∧
      (∀ l : ℕ, l.Prime → l ≠ p → ∀ y : SolTorsion B, l • y = 0 → y = 0) ∧
      ∀ v, (∀ x : killedBy A.Points p 1, f.pts x.val = 0 →
        e x (residueReduction p n v) = 0) ↔
        v ∈ (planeMap first last middle).range.comap (residueReduction p n) := by
  let W := (quotientKernel first last middle e).map (killedBy A.Points p 1).subtype
  let : Finite (killedBy A.Points p 1) := Finite.of_injective
    (fun x => (e x : ((Fin n → ZMod p) × (Fin n → ZMod p)) → ZMod p))
    (fun _ _ he => e.injective (LinearMap.ext (congrFun he)))
  have fin : (W : Set A.Points).Finite :=
    ((Set.toFinite (Set.univ : Set (killedBy A.Points p 1))).image
      (killedBy A.Points p 1).subtype).subset (by
        rintro _ ⟨x,_,rfl⟩
        exact ⟨x,Set.mem_univ _,rfl⟩)
  have stable : ∀ g : Gal K, ∀ x ∈ W, g • x ∈ W := by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨x,hx,(triv g x).symm⟩
  have killed : ∀ x ∈ W, p • x = 0 := by
    rintro _ ⟨x,hx,rfl⟩
    simpa using (show (p^1) • x.val = 0 from x.property)
  obtain ⟨B,f,u,dim,sur,ker,uf,fu,other⟩ := ground_quotient quotients A W fin stable killed away
  refine ⟨B,f,u,dim,sur,uf,fu,other,fun v => ?_⟩
  rw [← quotientKernel_dual first last middle hm e v]
  have eq (x : killedBy A.Points p 1) :
      f.pts x.val = 0 ↔ x ∈ quotientKernel first last middle e := by
    rw [← AddMonoidHom.mem_ker,ker]
    constructor
    · rintro ⟨y,hy,he⟩
      exact (show y = x from Subtype.ext he) ▸ hy
    · exact fun hx => ⟨x,hx,rfl⟩
  simp only [eq]

end Q473Plus

