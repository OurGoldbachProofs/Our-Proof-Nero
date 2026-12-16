import Q484.Tensor.Torsor
import Q484.Tensor.Relabel

namespace Q484.Tensor

variable {A : Type*} [AddCommGroup A] {N n : ℕ} [NeZero N]

-- Taking j = 0 isolates the linear part without choosing any column,
-- so this argument also applies when n = 0.
theorem torsionLinearAction (b : (Fin n → ZMod N) →+ A)
    (σ : A ≃+ A) (Q : A) (c : MarkedCode N n)
    (hc : ∀ x, divisionRow b Q (markedRelabel c x) =
      (σ (divisionRow b Q x).1, fun k => σ ((divisionRow b Q x).2 k)))
    (v : Fin n → ZMod N) :
    b (fun i => ∑ j, c.2.2 i j * v j) = σ (b v) := by
  have h := congrArg Prod.fst (hc (0,v,0))
  simpa [divisionRow, markedRelabel] using h

theorem divisionRowUnit (b : (Fin n → ZMod N) →+ A)
    (hi : Function.Injective b) (hb : ∀ y : A, N • y = 0 → ∃ v, b v = y)
    (σ : A ≃+ A) (Q : A) (hQ : σ (N • Q) = N • Q) (χ : ZMod N) :
    ∃ t : Fin n → ZMod N, ∃ M : (Matrix (Fin n) (Fin n) (ZMod N))ˣ,
      ∀ x : MarkedCode N n,
        divisionRow b Q (markedRelabel (χ,t,M.val) x) =
          (σ (divisionRow b Q x).1, fun k => σ ((divisionRow b Q x).2 k)) := by
  have hQi : σ.symm (N • Q) = N • Q := σ.symm_apply_eq.mpr hQ.symm
  obtain ⟨⟨u,t,M⟩, hu, hc⟩ := divisionRowAction b hb σ.toAddMonoidHom Q hQ χ
  change u = χ at hu
  subst u
  obtain ⟨⟨w,s,L⟩, _, hd⟩ := divisionRowAction b hb σ.symm.toAddMonoidHom Q hQi χ
  have hm := torsionLinearAction b σ Q (χ,t,M) hc
  have hl := torsionLinearAction b σ.symm Q (w,s,L) hd
  change ∀ v, b (fun i => ∑ j, M i j * v j) = σ (b v) at hm
  change ∀ v, b (fun i => ∑ j, L i j * v j) = σ.symm (b v) at hl
  have hML : Matrix.of M * Matrix.of L = 1 := by
    ext i k
    have h := hm (fun j => L j k)
    have h' := hl (fun j => if k = j then 1 else 0)
    simp at h'
    rw [h', σ.apply_symm_apply] at h
    simpa [Matrix.mul_apply, Matrix.one_apply, eq_comm] using congrFun (hi h) i
  have hLM : Matrix.of L * Matrix.of M = 1 := by
    ext i k
    have h := hl (fun j => M j k)
    have h' := hm (fun j => if k = j then 1 else 0)
    simp at h'
    rw [h', σ.symm_apply_apply] at h
    simpa [Matrix.mul_apply, Matrix.one_apply, eq_comm] using congrFun (hi h) i
  exact ⟨t, ⟨Matrix.of M, Matrix.of L, hML, hLM⟩, hc⟩

end Q484.Tensor
