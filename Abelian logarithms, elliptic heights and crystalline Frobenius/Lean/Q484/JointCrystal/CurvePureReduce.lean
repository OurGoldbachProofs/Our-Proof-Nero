import Q484.JointCrystal.CurvePureDouble
namespace Q484.JointCrystal
open Q484.Height

variable {E D Γ : Type} [AddCommGroup E] [AddCommGroup D] [Group Γ]
  [DistribMulAction Γ E] [DistribMulAction Γ D] {N p : ℕ}

def pureCompatible (h : p ∣ N) (b : killedBy N E ≃+ ZMod N × ZMod N)
    (c : killedBy p E ≃+ ZMod p × ZMod p) : Prop :=
  ∀ x : ZMod N × ZMod N, (c.symm (ZMod.castHom h (ZMod p) x.1,
      ZMod.castHom h (ZMod p) x.2)).val = (N/p) • (b.symm x).val

theorem pureColumn_reduce (h : p ∣ N) (b : killedBy N E ≃+ ZMod N × ZMod N)
    (c : killedBy p E ≃+ ZMod p × ZMod p) (hc : pureCompatible h b c)
    (g : Γ) (x : ZMod N × ZMod N) :
    (ZMod.castHom h (ZMod p) (Q484.Height.pureColumn N b g x).1,
     ZMod.castHom h (ZMod p) (Q484.Height.pureColumn N b g x).2) =
    Q484.Height.pureColumn p c g (ZMod.castHom h (ZMod p) x.1,
      ZMod.castHom h (ZMod p) x.2) := by
  apply c.symm.injective
  apply Subtype.ext
  rw [hc]
  unfold Q484.Height.pureColumn
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddEquiv.symm_apply_apply]
  change (N/p) • (g • (b.symm x).val) =
    g • (c.symm (ZMod.castHom h (ZMod p) x.1,ZMod.castHom h (ZMod p) x.2)).val
  rw [hc, smul_comm]

theorem pureBlock_reduce (h : p ∣ N) (b : killedBy N E ≃+ ZMod N × ZMod N)
    (c : killedBy p E ≃+ ZMod p × ZMod p) (hc : pureCompatible h b c)
    (g : Γ) (X : Matrix (Fin 2) (Fin 2) (ZMod N)) :
    (pureBlock N b g X).map (ZMod.castHom h (ZMod p)) =
    pureBlock p c g (X.map (ZMod.castHom h (ZMod p))) := by
  ext i j
  have he := pureColumn_reduce h b c hc g (X 0 j,X 1 j)
  fin_cases i
  · exact congrArg Prod.fst he
  · exact congrArg Prod.snd he

theorem doublePure_reduce (h : p ∣ N)
    (b : killedBy N E ≃+ ZMod N × ZMod N) (c : killedBy N D ≃+ ZMod N × ZMod N)
    (u : killedBy p E ≃+ ZMod p × ZMod p) (v : killedBy p D ≃+ ZMod p × ZMod p)
    (hb : pureCompatible h b u) (hc : pureCompatible h c v)
    (A : Matrix (Fin 2) (Fin 2) (ZMod p))
    (lift : ∃ g : Γ, ∀ S T, doublePure p u v g (S,T) = (S,A*T)) :
    ∃ g : Γ, ∀ X : PureCopies (ZMod N),
      (doublePure N b c g X).1.map (ZMod.castHom h (ZMod p)) =
        X.1.map (ZMod.castHom h (ZMod p)) ∧
      (doublePure N b c g X).2.map (ZMod.castHom h (ZMod p)) =
        A * X.2.map (ZMod.castHom h (ZMod p)) := by
  obtain ⟨g,hg⟩ := lift
  refine ⟨g,?_⟩
  intro X
  have he := hg (X.1.map (ZMod.castHom h (ZMod p))) (X.2.map (ZMod.castHom h (ZMod p)))
  simp only [doublePure_apply, pureBlock_reduce h b u hb, pureBlock_reduce h c v hc]
  exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

end Q484.JointCrystal
