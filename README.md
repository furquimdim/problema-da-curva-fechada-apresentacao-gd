# Problema da Curva Fechada — Apresentação GD

Nota técnica preparatória, estudo de caso diagnóstico sobre a família $(\kappa_0, 2\alpha\cos s)$ em $\mathbb{R}^3$ e formalização completa em **Lean 4 + Mathlib v4.21.0** dos seis teoremas em formulação espinorial unificada.

## Estrutura do Repositório

```text
.
├── artigo/
│   ├── Problema_da_Curva_Fechada_R3.tex   # Fonte LaTeX da nota técnica e estudo de caso
│   ├── Problema_da_Curva_Fechada_R3.bib   # Referências bibliográficas (BibTeX)
│   ├── Problema_da_Curva_Fechada_R3.pdf   # PDF compilado
│   └── figura1_dg26.png                   # Figura numérica heurística do Teorema 5
└── lean/
    ├── lean-toolchain                     # Versão do compilador (leanprover/lean4:v4.21.0)
    ├── lakefile.toml                      # Configuração do projeto Lake
    ├── lake-manifest.json                 # Manifesto travado de dependências (Mathlib v4.21.0)
    ├── TheoremStatements.lean             # Módulo agregador dos enunciados
    ├── Statements/
    │   ├── CoreDefinitions.lean           # Definições geométricas, analíticas e espinoriais
    │   ├── Statement_T1.lean              # Teorema 1: Obstrução de Galois diferencial (Kovacic)
    │   ├── Statement_T2.lean              # Teorema 2: Violação universal de Magnus via Fenchel
    │   ├── Statement_T3.lean              # Teorema 3: Caracterização global SU(2) / Peano–Baker
    │   ├── Statement_T4.lean              # Teorema 4: Densidade de Zariski e não-algebricidade
    │   ├── Statement_T5.lean              # Teorema 5: Identidade paramétrica de Bessel J₀ e Kovacic
    │   └── Statement_T6.lean              # Teorema 6: Variação SE(3), Struve H₀ e suporte de Fourier
    ├── KovacicCommon.lean                 # Auxiliares comuns do algoritmo de Kovacic
    ├── MainProof.lean                     # Prova principal integradora
    └── Proof_*.lean                       # 26 módulos de prova dos seis teoremas
```

## Compilação do Artigo (LaTeX)

A partir da pasta `artigo/`:

```bash
cd artigo
pdflatex Problema_da_Curva_Fechada_R3.tex
bibtex Problema_da_Curva_Fechada_R3
pdflatex Problema_da_Curva_Fechada_R3.tex
pdflatex Problema_da_Curva_Fechada_R3.tex
```

## Verificação Formal (Lean 4)

A partir da pasta `lean/` (com `elan` / Lean 4 instalados):

```bash
cd lean
lake exe cache get
lake build
```
