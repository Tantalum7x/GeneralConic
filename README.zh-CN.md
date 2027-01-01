# 一般形式二次曲线的 Lean 4 形式化

[English](README.md) | 简体中文

本项目对论文 *Unified Expressions for the Eccentricity, Foci, and Directrices of General Conics and Criteria for Degeneracy* 的结论做形式化验证。对由一般方程

$$Ax^2+Bxy+Cy^2+Dx+Ey+F=0$$

给出的二次曲线，论文用六个实系数直接表示离心率、焦点和准线，并判别全部退化与无实点的情形。下文的定理、引理和公式编号均按论文：定理 2.4（判别）、定理 3.1（离心率）、定理 4.1 和 4.2（准线与焦点）。

**核验状态**　在 Lean 4.19.0 和 Mathlib v4.19.0 下，23 个证明模块和 6 个算例相关模块构建通过，没有编译警告。反例、回归测试和 19 组 SymPy 测试均通过。全量公理审计只发现 `propext`、`Classical.choice`、`Quot.sound` 三条标准公理。

**证明范围**　定理 4.1、4.2 的六个分支已在 Lean 中统一验证。非退化抛物线恰有一组焦点与准线，实非圆椭圆和非退化双曲线各有两组，同一条准线的非零倍数写法不重复计数。九类判别表的几何结论、与经典不变量判别法的等价性和渐近线的距离极限也已纳入检查。

**核查边界**　项目验证下表列出的数学命题，不逐句复现论文的中间推导，也不验证外部文献的一般定理。配套程序 [`conic_analysis.m`](matlab/conic_analysis.m) 已用 GNU Octave 做数值复测，未在 MATLAB 中运行，也没有证明一般的浮点误差上界。

## 阅读入口

| 论文位置 | 源码 | 主要声明 |
|---|---|---|
| 定义 2.1 至 2.3，式（2.1）至（2.9） | [Definitions](GeneralConic/Definitions.lean)、[CoefficientMatching](GeneralConic/CoefficientMatching.lean)、[Proportionality](GeneralConic/Proportionality.lean) | `Conic`、`Pair`、`Pair.Locus`、`Pair.represents`、`proportional_of_same_zeros` |
| 定理 2.4，附录 A | [Classification](GeneralConic/Classification.lean)、[ParallelLines](GeneralConic/ParallelLines.lean)、[Geometry](GeneralConic/Geometry.lean)、[InvariantTable](GeneralConic/InvariantTable.lean) | `classify`、`classify?`、`classify_degenerate`、`classification_geometry`、`invariant_classification`、`square_identity`（A.2）、`hyperbolic_factors_paper` |
| 定理 3.1，式（3.1）至（3.8）、（3.14） | [Eccentricity](GeneralConic/Eccentricity.lean)、[Focus](GeneralConic/Focus.lean) | `eccentricity_equation`、`eccSq_of_pair`、`eccSq_of_locus`、`focus_directrix` |
| 引理 3.2，式（3.9）至（3.11），附录 B | [Center](GeneralConic/Center.lean)、[Proportionality](GeneralConic/Proportionality.lean) | `reflection`、`translate`、`center_of_symmetry_iff` |
| 引理 3.3，式（3.12）、（3.13） | [Asymptotes](GeneralConic/Asymptotes.lean)、[AsymptoteLimit](GeneralConic/AsymptoteLimit.lean) | `sec_half`、`eccSq_from_angle`、`hyperbola_asymptotes` |
| 注 3.4、3.5 | [ConjugateHyperbola](GeneralConic/ConjugateHyperbola.lean)、[Invariants](GeneralConic/Invariants.lean) | `conjugate_factorization`、`root_selection`、`scale_selection` |
| 定理 4.1、4.2，式（4.1）至（4.21） | [ExplicitFormula](GeneralConic/ExplicitFormula.lean) 及其导入的模块 | `explicit_formula`、`explicit_represents`、`parabolic_formula`、`ellipse_two`、`hyperbola_two` |
| 第 5 节，式（5.1）至（5.11） | [Examples](Examples.lean) | 三个算例，分别用分段公式、坐标变换和文献 [13] 的公式核查 |

## 编译与复核

项目固定使用 Lean 4.19.0 和 Mathlib v4.19.0，版本依据见 [Mathlib 的工具链文件](https://github.com/leanprover-community/mathlib4/blob/v4.19.0/lean-toolchain)。需要 Git 和 [elan](https://github.com/leanprover/elan)。首次构建需要联网取得编译器、依赖及缓存。在本目录执行

```bash
bash scripts/check.sh
```

脚本构建 `GeneralConic` 和 `Examples`，再运行[反例](tests/Issues.lean)、[回归测试](tests/Regression.lean)和[公理审计](tests/Audit.lean)。审计遍历两个入口导入的全部项目模块，发现项目自定义公理、占位证明或三条标准公理以外的依赖时，脚本以非零状态退出。

请随项目保留 `lake-manifest.json`。脚本仅在没有清单时执行 `lake update`，缺少 Mathlib 编译缓存时执行 `lake exe cache get`。为规避新版 macOS 上的链接问题，脚本默认设置 `MACOSX_DEPLOYMENT_TARGET=13.0`，手动执行 Lake 命令前请自行设置。

独立的代数核查使用 SymPy。

```bash
python3 -m venv .venv
.venv/bin/python3 -m pip install -r requirements.txt
.venv/bin/python3 tests/check_algebra.py
```

测试使用有理数和符号根式，不依赖 MATLAB。装有 `octave-cli` 时，还可以复测配套程序。

```bash
.venv/bin/python3 tests/check_octave.py
```

该脚本按论文的下标次序逐组比较三个算例，并核对 13 个判别输入的输出类型，其中包括判别量在浮点运算中不恰为零的输入。

## 数学约定

- 交叉项是 $Bxy$，故系数矩阵的非对角元为 $B/2$。`delta` 表示 Δ，`smallDelta` 表示 δ。
- `Pair.t` 表示离心率的平方，距离定义取正平方根。论文第 4 节用来表示法向分量比值的变量 t 是另一个量。
- `Pair.Valid` 要求准线法向量非零、离心率平方为正、焦点不在准线上。圆按论文约定单独看待，不给出有限准线。
- `Conic.scale k = p.equation` 同时表示六个系数的匹配。用同一条准线的不同倍数书写方程时，比例因子会变。只有按论文的方式规范化后，比例因子才等于 −sgn(det M)。
- `Conic.shifted` 和中心公式只在 Δ 非零时有意义。已知 `hq : q.Quadratic` 时使用 `q.classify hq` 和 `q.classify_degenerate hq`。任意六个系数可使用 `q.classify?`，当 A、B、C 全为零时得到 `none`。这些函数定义在实数上，未提供浮点求解器。

## 如何读总定理

- 给定 `hd : q.det ≠ 0`、`hp : q.HasPoint`、`hn : q.Noncircle`，调用 `q.explicit_formula hd hp hn`。
- `q.explicitPair 1` 取上号，`q.explicitPair (-1)` 取下号，分别对应论文的下标 1 和 2。抛物线的两个值相同。`UniquePair` 和 `ExactlyTwo` 均对所有满足原始距离定义的有效表示作出结论。
- 对具体类型可直接使用 `parabolic_formula`、`ellipse_two` 和 `hyperbola_two`。后两者的结论同时包含两焦点互异、两准线互异以及没有其他解。

## 配套 MATLAB 程序

[`matlab/conic_analysis.m`](matlab/conic_analysis.m) 是公式的数值实现。`conic_analysis(A, B, C, D, E, F)` 输出曲线类型；对实的非退化曲线，还输出离心率、焦点和准线，并画出图形。程序可在 MATLAB 和 GNU Octave 中运行。“等于零”的判断使用相对容差，默认 1e-9，可用第七个参数修改。

## 许可证

本项目以 [MIT 许可证](LICENSE) 发布。许可证适用于本仓库中的源代码（Lean 项目、测试以及配套的 MATLAB 程序），不适用于论文正文。

## 引用

使用本项目的代码时请引用论文，见 [`CITATION.cff`](CITATION.cff)。
