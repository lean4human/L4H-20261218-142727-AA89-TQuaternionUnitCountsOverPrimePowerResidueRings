import Mathlib

namespace TelveenusUnits

abbrev A (n : ℕ) := QuadraticAlgebra (ZMod n) (-3) 0

private def toFin (n : ℕ) [NeZero n] : ZMod n ≃ Fin n where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun k := (k.val : ZMod n)
  left_inv := ZMod.natCast_zmod_val
  right_inv k := Fin.ext (ZMod.val_natCast_of_lt k.isLt)

private def reduceCoord (p m : ℕ) [NeZero p] [NeZero (m*p)] :
    ZMod (m*p) ≃ ZMod p × Fin m :=
  (toFin (m*p)).trans
    (finProdFinEquiv.symm.trans
      ((Equiv.prodComm (Fin m) (Fin p)).trans
        ((toFin p).symm.prodCongr (Equiv.refl _))))

private theorem reduceCoord_fst (p m : ℕ) [NeZero p] [NeZero (m*p)]
    (x : ZMod (m*p)) :
    (reduceCoord p m x).1 = ZMod.castHom (dvd_mul_left p m) (ZMod p) x := by
  change ((x.val % p : ℕ) : ZMod p) = _
  rw [ZMod.natCast_mod]
  conv_rhs => rw [← ZMod.natCast_zmod_val x, map_natCast]

private def reducePair (p m : ℕ) [NeZero p] [NeZero (m*p)] :
    A (m*p) ≃ A p × (Fin m × Fin m) where
  toFun x :=
    let r := reduceCoord p m x.re
    let i := reduceCoord p m x.im
    (⟨r.1, i.1⟩, (r.2, i.2))
  invFun y :=
    ⟨(reduceCoord p m).symm (y.1.re, y.2.1),
      (reduceCoord p m).symm (y.1.im, y.2.2)⟩
  left_inv x := by
    cases x
    simp
  right_inv y := by
    rcases y with ⟨⟨a,b⟩,c,d⟩
    simp only [Equiv.apply_symm_apply]

private noncomputable def unitsEquivSubtype (R : Type*) [Monoid R] :
    Rˣ ≃ {r : R // IsUnit r} where
  toFun u := ⟨u, u.isUnit⟩
  invFun r := r.property.unit
  left_inv u := Units.ext (IsUnit.unit_spec u.isUnit)
  right_inv r := Subtype.ext (IsUnit.unit_spec r.property)

private theorem zmod_unit_reduce (p e : ℕ) [NeZero (p^e*p)]
    (x : ZMod (p^e*p)) :
    IsUnit x ↔ IsUnit (ZMod.castHom (dvd_mul_left p (p^e)) (ZMod p) x) := by
  let t := x.val
  have h1 : x = (t : ZMod (p^e*p)) := (ZMod.natCast_zmod_val x).symm
  rw [h1, map_natCast, ZMod.isUnit_iff_coprime, ZMod.isUnit_iff_coprime,
    Nat.coprime_mul_iff_right]
  exact ⟨And.right, fun h => ⟨h.pow_right _, h⟩⟩

private theorem quaternion_unit_reduce (p e : ℕ) [NeZero p]
    [NeZero (p^e*p)] (x : A (p^e*p)) :
    IsUnit x ↔ IsUnit (reducePair p (p^e) x).1 := by
  let red := ZMod.castHom (dvd_mul_left p (p^e)) (ZMod p)
  have hnorm : red x.norm = (reducePair p (p^e) x).1.norm := by
    simp only [QuadraticAlgebra.norm_def, reducePair, reduceCoord_fst, map_add, map_mul,
      map_sub, map_neg, map_zero, map_ofNat, red]
    rfl
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, QuadraticAlgebra.isUnit_iff_norm_isUnit,
    ← hnorm]
  exact zmod_unit_reduce p e x.norm

theorem count (p e : ℕ) (hp : p.Prime) (he : 0 < e) :
    Nat.card (Units (A (p ^ e))) =
      p ^ (2 * (e - 1)) * Nat.card (Units (A p)) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  rw [pow_succ, Nat.succ_sub_one, pow_mul']
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : NeZero (p^e*p) := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) hp.ne_zero⟩
  let liftEquiv : {x : A (p^e*p) // IsUnit x} ≃
      {x : A p × (Fin (p^e) × Fin (p^e)) // IsUnit x.1} :=
    (reducePair p (p^e)).subtypeEquiv (quaternion_unit_reduce p e)
  let splitEquiv : {x : A p × (Fin (p^e) × Fin (p^e)) // IsUnit x.1} ≃
      {x : A p // IsUnit x} × (Fin (p^e) × Fin (p^e)) :=
    Equiv.prodSubtypeFstEquivSubtypeProd
  let e' := (unitsEquivSubtype _).trans (liftEquiv.trans (splitEquiv.trans
    ((unitsEquivSubtype _).symm.prodCongr (Equiv.refl _))))
  rw [Nat.card_congr e', Nat.card_prod, Nat.card_prod, Nat.card_fin,
    sq, mul_comm]

end TelveenusUnits
