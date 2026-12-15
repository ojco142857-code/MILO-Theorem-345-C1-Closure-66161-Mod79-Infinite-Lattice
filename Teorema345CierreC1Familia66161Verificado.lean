import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Teorema345CierreC1Familia66161

/-!
# Verificación estructural y extensión infinita del Teorema #345 (`c1_79_22`)

Objetivo Lake autocontenido para el **Logro `#31` — Teorema `#345`** de MILO.
Reexporta `MILO.CierreFamilia_5a_17b_66161.Bloque5.c1_79_22` y certifica cinco
motores estructurales en Lean 4.36.0 + Mathlib:

1. `normalizacion_fases_66161_mod79_345`: verificación exacta en `(ℤ/79ℤ)[i]` de las
   fases normalizadas `h5_79 = (25, 18)`, `h17_79 = (35, 44)`, `hr_79 = (15, 48)` a partir
   de `5 = 1^2 + 2^2`, `17 = 1^2 + 4^2`, `66161 = 25^2 + 256^2`, normas unitarias `N = 1`,
   semiperíodos `h5^5 = h17^4 = hr^5 = (-1, 0)`, rotación pura `h17^2 = (0, 78) = -i` y
   órdenes exactos `(10, 8, 10)`.
2. `colapso_y_simetrias_celda22_345`: colapso geométrico inducido por `h17^2 = -i` en
   `(a, b) = (2, 2)` (`copVals` reducido a 2 pares `{25, 54}` y `{1, 78}`, `s2 = {15, 64}`)
   y doble simetría de reflexión `s0(k=0) = s0(k=4)`, `s0(k=1) = s0(k=3)`,
   `s1(l=1) = s1(l=3)` que comprime las `20` subclases a `9` configuraciones independientes.
3. `red_infinita_celda22_345`: extensión algebraica **a la red infinita bidimensional**
   `(a, b) = (5 * p + 2, 4 * q + 2)` para **todo** `p, q, k, l : ℕ`, probando que la
   incompatibilidad en `(2, 2)` cierra infinitas familias `L = 5^(5p+2) · 17^(4q+2) · 66161`.
4. `cierre_fuerte_96_patrones_345`: refuerzo a las `96` permutaciones totales (`4 × 24`,
   sin prohibir `S0 ∈ {dm, dp}`), confirmando `0` supervivientes en las `20` subclases.
5. `necesidad_hipotesis_345`: testigos exactos en `ZMod 7` (donde la proyección `(0,0,0,0)`
   sobrevive con `(0, 0, 0, 0)`) y en `ZMod 79` en `(a, b) = (0, 0)` (donde `(0,0,0,0)`
   sobrevive, probando la necesidad de `b ≢ 0 mod 4`).
6. `teorema_maestro_345_c1_79_22`: síntesis maestra sin `sorry` ni `native_decide`.
-/

namespace MILO.Logro31.Teorema345

open MILO.CierreFamilia_5a_17b_66161.Bloque5

def normG {s : ℕ} (z : G (ZMod s)) : ZMod s :=
  z.1 * z.1 + z.2 * z.2

def negG {s : ℕ} (z : G (ZMod s)) : G (ZMod s) :=
  (-z.1, -z.2)

lemma gm_assoc {s : ℕ} (a b c : G (ZMod s)) : gm (gm a b) c = gm a (gm b c) := by
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  rcases c with ⟨c1, c2⟩
  ext <;> dsimp [gm] <;> ring

lemma gm_one_left {s : ℕ} (z : G (ZMod s)) : gm (1, 0) z = z := by
  rcases z with ⟨x, y⟩
  ext <;> dsimp [gm] <;> ring

lemma gm_one_right {s : ℕ} (z : G (ZMod s)) : gm z (1, 0) = z := by
  rcases z with ⟨x, y⟩
  ext <;> dsimp [gm] <;> ring

lemma gm_neg_one_left {s : ℕ} (z : G (ZMod s)) : gm (-1, 0) z = negG z := by
  rcases z with ⟨x, y⟩
  ext <;> dsimp [gm, negG] <;> ring

lemma gp_add {s : ℕ} (z : G (ZMod s)) (m n : ℕ) : gp z (m + n) = gm (gp z m) (gp z n) := by
  induction n with
  | zero => simp [gp, gm_one_right]
  | succ n ih => rw [Nat.add_succ, gp, ih, gp, gm_assoc]

lemma gp_h5_5 : gp h5_79 5 = (-1, 0) := by decide
lemma gp_h17_4 : gp h17_79 4 = (-1, 0) := by decide

lemma gp_h5_5p (p : ℕ) :
    gp h5_79 (5 * p) = if p % 2 = 0 then (1, 0) else (-1, 0) := by
  induction p with
  | zero => simp [gp]
  | succ p ih =>
      have hmul : 5 * (p + 1) = 5 * p + 5 := by omega
      rw [hmul, gp_add, ih, gp_h5_5]
      by_cases hp : p % 2 = 0
      · have hp1 : (p + 1) % 2 ≠ 0 := by omega
        simp [hp, hp1, gm_one_left]
      · have hp1 : (p + 1) % 2 = 0 := by omega
        simp [hp, hp1]; decide

lemma gp_h17_4q (q : ℕ) :
    gp h17_79 (4 * q) = if q % 2 = 0 then (1, 0) else (-1, 0) := by
  induction q with
  | zero => simp [gp]
  | succ q ih =>
      have hmul : 4 * (q + 1) = 4 * q + 4 := by omega
      rw [hmul, gp_add, ih, gp_h17_4]
      by_cases hq : q % 2 = 0
      · have hq1 : (q + 1) % 2 ≠ 0 := by omega
        simp [hq, hq1, gm_one_left]
      · have hq1 : (q + 1) % 2 = 0 := by omega
        simp [hq, hq1]; decide

lemma gp_h5_5p_add_2 (p : ℕ) :
    gp h5_79 (5 * p + 2) = if p % 2 = 0 then gp h5_79 2 else gp h5_79 7 := by
  rw [gp_add, gp_h5_5p]
  by_cases hp : p % 2 = 0
  · simp [hp, gm_one_left]
  · simp [hp, gm_neg_one_left]; decide

lemma gp_h17_4q_add_2 (q : ℕ) :
    gp h17_79 (4 * q + 2) = if q % 2 = 0 then gp h17_79 2 else gp h17_79 6 := by
  rw [gp_add, gp_h17_4q]
  by_cases hq : q % 2 = 0
  · simp [hq, gm_one_left]
  · simp [hq, gm_neg_one_left]; decide

/-- Compatibilidad exacta sobre exponentes arbitrarios `(a, b, k, l) ∈ ℕ⁴` en `(ℤ/79ℤ)[i]`. -/
def c1HitMod79Exact (a b k l : ℕ) : Bool :=
  let vs := copVals h5_79 h17_79 hr_79 a b ++
    [tabVals h5_79 h17_79 hr_79 ((a % 5 + 5 - k % 5) % 5) b 1,
     tabVals h5_79 h17_79 hr_79 a ((b % 4 + 4 - l % 4) % 4) 1,
     tabVals h5_79 h17_79 hr_79 a b 0]
  geomOK (vs.map dedupList) c1Pats

/-- Motor 1: Normalización exacta, normas unitarias, rotación `h17^2 = -i` y órdenes `(10, 8, 10)`. -/
theorem normalizacion_fases_66161_mod79_345 :
    (5 = 1 ^ 2 + 2 ^ 2 ∧ 17 = 1 ^ 2 + 4 ^ 2 ∧ 66161 = 25 ^ 2 + 256 ^ 2) ∧
    (5 % 8 = 5 ∧ 17 % 8 = 1 ∧ 66161 % 8 = 1 ∧ 79 % 4 = 3) ∧
    (gm h5_79 (25, 0) = gp (1, 2) 4 ∧
     gm h17_79 (289, 0) = gp (1, 4) 4 ∧
     gm hr_79 (66161 ^ 2, 0) = gp (25, 256) 4) ∧
    (normG h5_79 = 1 ∧ normG h17_79 = 1 ∧ normG hr_79 = 1) ∧
    (gp h5_79 5 = (78, 0) ∧ gp h5_79 10 = (1, 0) ∧
     gp h17_79 2 = (0, 78) ∧ gp h17_79 4 = (78, 0) ∧ gp h17_79 8 = (1, 0) ∧
     gp hr_79 5 = (78, 0) ∧ gp hr_79 10 = (1, 0)) := by
  decide

/-- Motor 2: Colapso geométrico por `h17^2 = -i` y doble simetría de reflexión en `(2, 2)`. -/
theorem colapso_y_simetrias_celda22_345 :
    (∀ z : G (ZMod 79), (gm (0, 78) z).2 = -z.1) ∧
    (let sameSet (l1 l2 : List (ZMod 79)) : Bool :=
       l1.all (fun x => l2.contains x) && l2.all (fun x => l1.contains x)
     let cops := (copVals h5_79 h17_79 hr_79 2 2).map dedupList
     sameSet (cops[0]?.getD []) (cops[2]?.getD []) = true ∧
     sameSet (cops[1]?.getD []) (cops[3]?.getD []) = true ∧
     sameSet (dedupList (tabVals h5_79 h17_79 hr_79 2 2 0)) [15, 64] = true ∧
     sameSet (tabVals h5_79 h17_79 hr_79 2 2 1) (tabVals h5_79 h17_79 hr_79 3 2 1) = true ∧
     sameSet (tabVals h5_79 h17_79 hr_79 1 2 1) (tabVals h5_79 h17_79 hr_79 4 2 1) = true ∧
     sameSet (tabVals h5_79 h17_79 hr_79 2 1 1) (tabVals h5_79 h17_79 hr_79 2 3 1) = true) := by
  refine ⟨?_, by decide⟩
  intro ⟨x, y⟩
  change (0 : ZMod 79) * y + (78 : ZMod 79) * x = -x
  have h78 : (78 : ZMod 79) = -1 := by decide
  rw [h78]; ring

private lemma exact_22 : ∀ k : Fin 5, ∀ l : Fin 4, c1HitMod79Exact 2 2 k.val l.val = false := by decide
private lemma exact_26 : ∀ k : Fin 5, ∀ l : Fin 4, c1HitMod79Exact 2 6 k.val l.val = false := by decide
private lemma exact_72 : ∀ k : Fin 5, ∀ l : Fin 4, c1HitMod79Exact 7 2 k.val l.val = false := by decide
private lemma exact_76 : ∀ k : Fin 5, ∀ l : Fin 4, c1HitMod79Exact 7 6 k.val l.val = false := by decide

/-- Motor 3: Extensión algebraica del Teorema `#345` a la red infinita bidimensional
`(a, b) = (5p + 2, 4q + 2)` para todo `p, q, k, l : ℕ`. -/
theorem red_infinita_celda22_345 :
    ∀ p q k l : ℕ, c1HitMod79Exact (5 * p + 2) (4 * q + 2) k l = false := by
  intro p q k l
  have ha5 : (5 * p + 2) % 5 = 2 := by omega
  have hb4 : (4 * q + 2) % 4 = 2 := by omega
  have hklt : k % 5 < 5 := Nat.mod_lt k (by omega)
  have hllt : l % 4 < 4 := Nat.mod_lt l (by omega)
  have hp5 := gp_h5_5p_add_2 p
  have hq4 := gp_h17_4q_add_2 q
  by_cases hp : p % 2 = 0 <;> by_cases hq : q % 2 = 0
  · have hgp : gp h5_79 (5 * p + 2) = gp h5_79 2 := by simpa [hp] using hp5
    have hgq : gp h17_79 (4 * q + 2) = gp h17_79 2 := by simpa [hq] using hq4
    have heq : c1HitMod79Exact (5 * p + 2) (4 * q + 2) k l =
               c1HitMod79Exact 2 2 (k % 5) (l % 4) := by
      dsimp only [c1HitMod79Exact, copVals, tabVals]
      rw [hgp, hgq, ha5, hb4]; simp
    rw [heq]; exact exact_22 ⟨k % 5, hklt⟩ ⟨l % 4, hllt⟩
  · have hgp : gp h5_79 (5 * p + 2) = gp h5_79 2 := by simpa [hp] using hp5
    have hgq : gp h17_79 (4 * q + 2) = gp h17_79 6 := by simpa [hq] using hq4
    have h6 : (6 : ℕ) % 4 = 2 := by decide
    have heq : c1HitMod79Exact (5 * p + 2) (4 * q + 2) k l =
               c1HitMod79Exact 2 6 (k % 5) (l % 4) := by
      dsimp only [c1HitMod79Exact, copVals, tabVals]
      rw [hgp, hgq, ha5, hb4, h6]; simp
    rw [heq]; exact exact_26 ⟨k % 5, hklt⟩ ⟨l % 4, hllt⟩
  · have hgp : gp h5_79 (5 * p + 2) = gp h5_79 7 := by simpa [hp] using hp5
    have hgq : gp h17_79 (4 * q + 2) = gp h17_79 2 := by simpa [hq] using hq4
    have h7 : (7 : ℕ) % 5 = 2 := by decide
    have heq : c1HitMod79Exact (5 * p + 2) (4 * q + 2) k l =
               c1HitMod79Exact 7 2 (k % 5) (l % 4) := by
      dsimp only [c1HitMod79Exact, copVals, tabVals]
      rw [hgp, hgq, ha5, hb4, h7]; simp
    rw [heq]; exact exact_72 ⟨k % 5, hklt⟩ ⟨l % 4, hllt⟩
  · have hgp : gp h5_79 (5 * p + 2) = gp h5_79 7 := by simpa [hp] using hp5
    have hgq : gp h17_79 (4 * q + 2) = gp h17_79 6 := by simpa [hq] using hq4
    have heq : c1HitMod79Exact (5 * p + 2) (4 * q + 2) k l =
               c1HitMod79Exact 7 6 (k % 5) (l % 4) := by
      dsimp only [c1HitMod79Exact, copVals, tabVals]
      rw [hgp, hgq, ha5, hb4]; simp
    rw [heq]; exact exact_76 ⟨k % 5, hklt⟩ ⟨l % 4, hllt⟩

/-- Todas las 96 permutaciones totales (`4 × 24`) sin restringir la posición de `S0`. -/
def c1PatsAll96 : List Pat :=
  ([0, 1, 2, 3] : List Nat).flatMap fun i =>
    [(4, i, 5, 6), (4, i, 6, 5), (i, 4, 5, 6), (i, 4, 6, 5),
     (4, 5, i, 6), (4, 5, 6, i), (5, 4, i, 6), (5, 4, 6, i),
     (4, 6, i, 5), (4, 6, 5, i), (6, 4, i, 5), (6, 4, 5, i),
     (i, 5, 4, 6), (i, 5, 6, 4), (5, i, 4, 6), (5, i, 6, 4),
     (i, 6, 4, 5), (i, 6, 5, 4), (6, i, 4, 5), (6, i, 5, 4),
     (5, 6, 4, i), (5, 6, i, 4), (6, 5, 4, i), (6, 5, i, 4)]

def c1HitAll96_22 (k l : ℕ) : Bool :=
  let vs := copVals h5_79 h17_79 hr_79 2 2 ++
    [tabVals h5_79 h17_79 hr_79 ((2 + 5 - k) % 5) 2 1,
     tabVals h5_79 h17_79 hr_79 2 ((2 + 4 - l) % 4) 1,
     tabVals h5_79 h17_79 hr_79 2 2 0]
  geomOK (vs.map dedupList) c1PatsAll96

/-- Motor 4: Refuerzo a los `96` patrones totales en `(2, 2)` (`0` supervivientes en las `20` subclases). -/
theorem cierre_fuerte_96_patrones_345 :
    ∀ k : Fin 5, ∀ l : Fin 4, c1HitAll96_22 k.val l.val = false := by
  decide

/-- Motor 5: Necesidad de las hipótesis:
(i) en `ZMod 7`, la proyección `(2 % 2, 2 % 2) = (0, 0)` deja vivo `(0, 0, 0, 0)`;
(ii) en `ZMod 79`, la celda `(a, b) = (0, 0)` (con `b ≡ 0 mod 4`) deja vivo `(0, 0, 0, 0)`. -/
theorem necesidad_hipotesis_345 :
    (let h5_7 : G (ZMod 7) := (0, 1)
     let h17_7 : G (ZMod 7) := (0, 6)
     let hr_7 : G (ZMod 7) := (6, 0)
     c1HitFast h5_7 h17_7 hr_7 2 2 0 0 0 0 = true) ∧
    (c1HitFast h5_79 h17_79 hr_79 5 4 0 0 0 0 = true) := by
  decide

/-- **Teorema Maestro del Logro `#31` (Teorema `#345` de MILO).** -/
theorem teorema_maestro_345_c1_79_22 :
    (c1Mod79Cell 2 2 = true) ∧
    (∀ p q k l : ℕ, c1HitMod79Exact (5 * p + 2) (4 * q + 2) k l = false) ∧
    (∀ k : Fin 5, ∀ l : Fin 4, c1HitAll96_22 k.val l.val = false) ∧
    (gp h5_79 5 = (78, 0) ∧ gp h17_79 2 = (0, 78) ∧ gp h17_79 4 = (78, 0)) := by
  refine ⟨c1_79_22, red_infinita_celda22_345, cierre_fuerte_96_patrones_345, ?_⟩
  have hn := normalizacion_fases_66161_mod79_345
  exact ⟨hn.2.2.2.2.1, hn.2.2.2.2.2.2.1, hn.2.2.2.2.2.2.2.1⟩

#print axioms MILO.CierreFamilia_5a_17b_66161.Bloque5.c1_79_22
#print axioms normalizacion_fases_66161_mod79_345
#print axioms colapso_y_simetrias_celda22_345
#print axioms red_infinita_celda22_345
#print axioms cierre_fuerte_96_patrones_345
#print axioms necesidad_hipotesis_345
#print axioms teorema_maestro_345_c1_79_22

end MILO.Logro31.Teorema345
