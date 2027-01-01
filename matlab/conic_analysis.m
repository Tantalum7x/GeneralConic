function conic_analysis(A, B, C, D, E, F, tol)
% CONIC_ANALYSIS  Type, eccentricity, foci and directrices of a general conic.
%
%   conic_analysis(A, B, C, D, E, F) analyses the conic
%
%       A x^2 + B x y + C y^2 + D x + E y + F = 0
%
%   in three steps: (1) classification, including all degenerate and
%   non-real cases; (2) eccentricity, foci and directrices of a real
%   nondegenerate conic; (3) a plot of the curve with its foci and directrices.
%
%   conic_analysis(A, B, C, D, E, F, tol) also sets the relative tolerance
%   used in every "equal to zero" test (default 1e-9). A quantity is treated
%   as zero when its absolute value does not exceed tol times the sum of the
%   absolute values of the terms it is computed from. This keeps the
%   classification stable when the coefficients are decimals or rounded
%   irrational numbers. Use tol = 0 for exact comparison.
%
%   conic_analysis() with no arguments runs a built-in example.
%
%   The program runs in MATLAB and in GNU Octave.

    if nargin == 0
        A = 1; B = 4; C = 4; D = 8; E = 21; F = 30;
    end
    if nargin < 7
        tol = 1e-9;
    end

    % 1. Classification
    info = classifyDegeneracy(A, B, C, D, E, F, tol);

    % 2. Eccentricity, foci and directrices (real nondegenerate conics only)
    F1 = []; F2 = []; L1 = []; L2 = [];
    if ~info.isDegenerate && ~info.isNoRealPoints
        [e, F1, F2, L1, L2] = computeEccentricityAndElements(A, B, C, D, E, F, tol);
        fprintf('Eccentricity e = %.6f\n', e);
        if ~isempty(F1)
            fprintf('Focus F1 = (%.6f, %.6f)\n', F1(1), F1(2));
        end
        if ~isempty(F2)
            fprintf('Focus F2 = (%.6f, %.6f)\n', F2(1), F2(2));
        end
        if ~isempty(L1)
            fprintf('Directrix L1: %s\n', formatLine(L1));
        end
        if ~isempty(L2)
            fprintf('Directrix L2: %s\n', formatLine(L2));
        end
    end

    % 3. Plot
    plotConic(A, B, C, D, E, F, info, F1, F2, L1, L2);
end


%% Function 1: classification
function info = classifyDegeneracy(A, B, C, D, E, F, tol)
% Classify the conic, print the result and return
%   info.isDegenerate    true for a degenerate conic
%   info.isNoRealPoints  true for an imaginary ellipse
%   info.isCircle        true for a circle
%   info.typeName        name of the conic type
%   info.delta / .alpha / .delta_par / .F_prime   auxiliary quantities

    % delta     : B^2 - 4AC  (> 0 hyperbolic, = 0 parabolic, < 0 elliptic)
    % alpha     : for delta = 0, the conic is degenerate exactly when alpha = 0
    % delta_par : for a degenerate parabolic conic, separates parallel,
    %             coincident and imaginary parallel lines
    delta     = B^2 - 4*A*C;
    alpha     = B*D*E - A*E^2 - C*D^2;
    delta_par = D^2 + E^2 - 4*F*(A+C);

    % Tolerance-based zero tests. Each quantity is compared with the sum of
    % the absolute values of its own terms.
    deltaIsZero    = isZero(delta,     B^2 + 4*abs(A*C),                       tol);
    alphaIsZero    = isZero(alpha,     abs(B*D*E) + abs(A)*E^2 + abs(C)*D^2,   tol);
    deltaParIsZero = isZero(delta_par, D^2 + E^2 + 4*abs(F*(A+C)),             tol);

    info.delta     = delta;
    info.alpha     = alpha;
    info.delta_par = delta_par;
    info.isCircle  = false;
    info.isNoRealPoints = false;

    % F_prime: constant term after translation to the center,
    % F' = F - alpha/delta. Only central conics (delta ~= 0) have a center.
    if ~deltaIsZero
        info.F_prime = F - alpha/delta;
        FprimeIsZero = isZero(info.F_prime, abs(F) + abs(alpha/delta), tol);
    else
        info.F_prime = NaN;
        FprimeIsZero = false;
    end

    if deltaIsZero
        % ===== Parabolic type =====
        if ~alphaIsZero
            info.isDegenerate = false;
            info.typeName = 'parabola';
        else
            % Degenerate: use delta_par to separate the cases
            info.isDegenerate = true;
            quadScale = max(abs([A, B, C, D, E, F]));
            if deltaParIsZero
                info.typeName = 'a pair of coincident lines';
            elseif max(abs([A, B, C])) <= tol * quadScale
                % All second-degree terms vanish: the equation is linear
                info.typeName = 'a single line';
            elseif delta_par > 0
                info.typeName = 'a pair of parallel lines';
            else
                info.typeName = 'a pair of imaginary parallel lines';
            end
        end

    elseif delta < 0
        % ===== Elliptic type =====
        % A*F' > 0: no real points; A*F' = 0: a single point
        if FprimeIsZero
            info.isDegenerate = true;
            info.typeName = 'a point';
        elseif A * info.F_prime > 0
            info.isDegenerate = false;
            info.isNoRealPoints = true;
            info.typeName = 'imaginary ellipse';
        else
            info.isDegenerate = false;
            info.typeName = 'ellipse';
            % A circle is the special case B = 0 and A = C
            if isZero(B, abs(A) + abs(B) + abs(C), tol) && ...
               isZero(A - C, abs(A) + abs(C), tol)
                info.isCircle = true;
            end
        end

    else
        % ===== Hyperbolic type =====
        % F' = 0: the conic degenerates to its two asymptotes
        if FprimeIsZero
            info.isDegenerate = true;
            info.typeName = 'a pair of intersecting lines';
        else
            info.isDegenerate = false;
            info.typeName = 'hyperbola';
        end
    end

    % --- Print the classification ---
    if info.isDegenerate
        fprintf('The conic is degenerate.\n');
        fprintf('It degenerates to %s.\n', info.typeName);
    else
        fprintf('The conic is nondegenerate.\n');
        fprintf('Type: %s.\n', info.typeName);
        if info.isCircle
            fprintf('In particular, the conic is a circle.\n');
        end
    end
    if info.isNoRealPoints
        fprintf('The conic has no real points; foci and directrices are not computed.\n');
    end
end


%% Function 2: eccentricity, foci and directrices
function [e, F1, F2, L1, L2] = computeEccentricityAndElements(A, B, C, D, E, F, tol)
% Eccentricity, foci and directrices of a real nondegenerate conic.
%   e       eccentricity
%   F1, F2  foci. A parabola has F1 only; for a circle F1 is the center
%           and F2 = []
%   L1, L2  directrices as function handles L(x,y) = a*x + b*y + c.
%           A parabola has L1 only; for a circle L1 = L2 = []
%   Focus Fi is paired with directrix Li.
%
% Cases:
%   parabola                  : (a,b) and c are read off from the coefficients
%   ellipse/hyperbola, B = 0  : axes parallel to the coordinate axes; the focal
%                               axis is chosen by comparing -F'/A and -F'/C
%   ellipse/hyperbola, B ~= 0 : first (a,b), the normal of the directrices,
%                               then the constant terms c1, c2

    if nargin < 7
        tol = 1e-9;
    end

    delta = B^2 - 4*A*C;
    F1 = []; F2 = []; L1 = []; L2 = [];

    quadSize    = abs(A) + abs(B) + abs(C);
    deltaIsZero = isZero(delta, B^2 + 4*abs(A*C), tol);
    BIsZero     = isZero(B, quadSize, tol);

    M = [A, B/2, D/2; B/2, C, E/2; D/2, E/2, F];
    % lambda: proportionality factor between the focus-directrix equation
    % (with a^2 + b^2 normalized as in the paper) and the given equation
    lambda = -sign(det(M));

    %% ---------- Parabola (delta = 0) ----------
    if deltaIsZero
        e = 1;
        % (a,b) is the normal vector of the directrix a*x + b*y + c = 0
        if BIsZero
            a = sqrt(abs(C));
            b = sqrt(abs(A));
        else
            a = sqrt(abs(C));
            b = -sign(lambda*B) * sqrt(abs(A));
        end
        a_sq = a^2;
        b_sq = b^2;
        % c follows from matching the constant and first-degree coefficients
        c = F * (a_sq + b_sq) / (a*D + b*E) ...
            - lambda * (D^2 + E^2) / (4*(a*D + b*E));
        % The focus is obtained from the same c
        F1 = [-(lambda*D/2 + a*c)/(a_sq + b_sq), ...
              -(lambda*E/2 + b*c)/(a_sq + b_sq)];
        L1 = @(x,y) a*x + b*y + c;
        return
    end

    %% ---------- Quantities shared by ellipses and hyperbolas ----------
    % F_prime: constant term after translation; (h,k): center
    F_prime = F - (B*D*E - A*E^2 - C*D^2) / delta;
    h = (B*E - 2*C*D) / (-delta);
    k = (B*D - 2*A*E) / (-delta);

    %% ---------- Eccentricity ----------
    eta = A + C;
    mu = sign(eta * det(M));
    e = sqrt((2*(delta + eta^2) + 2*mu*abs(eta)*sqrt(delta + eta^2)) / delta);

    %% ---------- B = 0: axes parallel to the coordinate axes ----------
    if BIsZero
        % Circle: F1 is the center; there are no directrices
        if A * C > 0 && isZero(A - C, abs(A) + abs(C), tol)
            F1 = [h, k];
            e = 0;
            return
        end
        % Compare -F'/A and -F'/C to find the direction of the focal axis
        if -F_prime/A > -F_prime/C
            % Focal axis parallel to the x-axis: directrices x = const
            F1 = [h + sqrt((A-C)*F_prime/(A*C)), k];
            F2 = [h - sqrt((A-C)*F_prime/(A*C)), k];
            a = 1; b = 0;
            c1 = -h + (F_prime/A)*sqrt(A*C/((A-C)*F_prime));
            c2 = -h - (F_prime/A)*sqrt(A*C/((A-C)*F_prime));
        else
            % Focal axis parallel to the y-axis: directrices y = const
            F1 = [h, k + sqrt((C-A)*F_prime/(A*C))];
            F2 = [h, k - sqrt((C-A)*F_prime/(A*C))];
            a = 0; b = 1;
            c1 = -k + (F_prime/C)*sqrt(A*C/((C-A)*F_prime));
            c2 = -k - (F_prime/C)*sqrt(A*C/((C-A)*F_prime));
        end
        L1 = @(x,y) a*x + b*y + c1;
        L2 = @(x,y) a*x + b*y + c2;
        return
    end

    %% ---------- B ~= 0: general case ----------
    % (a,b) is the normal vector of the directrices a*x + b*y + c = 0.
    if ~isZero(eta, quadSize, tol)
        % A + C ~= 0: a^2 and b^2 in terms of e^2 and A, C
        a_sq = abs(((e^2-1)*A + C) / (e^2*(2 - e^2)));
        b_sq = abs(((e^2-1)*C + A) / (e^2*(2 - e^2)));
        a = sqrt(a_sq);
        % The sign of b is fixed by the sign of the cross term
        b = -sign(lambda*B) * sqrt(b_sq);
    else
        % A + C = 0 (rectangular hyperbola): the formulas above have a zero
        % denominator and the case is treated separately
        e = sqrt(2);
        if ~isZero(A, quadSize, tol)
            % t = a/b, a root of the equation relating a and b
            t = (2*A - lambda*sqrt(delta)) / B;
            a = t * sqrt(lambda * A / (1 - t^2));
            b = sqrt(lambda * A / (1 - t^2));
        else
            % A = C = 0: only the xy term and first-degree terms remain
            a = sqrt(abs(B)) / 2;
            b = -lambda * B / (2*sqrt(abs(B)));
        end
        a_sq = a^2;
        b_sq = b^2;
    end

    % Constant terms c1, c2 of the two directrices: the roots of
    %   (e^4 - e^2) c^2 + linCoef c + const = 0,
    % where linCoef is the first-degree coefficient and disc is the square
    % root of the discriminant
    linCoef = lambda * e^2 * (a*D + b*E) / (a_sq + b_sq);
    disc    = sqrt(linCoef^2 - 4*(e^4 - e^2) * ...
                  ((D^2 + E^2)/(4*(a_sq + b_sq)) - lambda*F));
    c1 = (-linCoef + disc) / (2*(e^4 - e^2));
    c2 = (-linCoef - disc) / (2*(e^4 - e^2));
    % Each focus is computed from the constant term of its own directrix
    F1 = [-(lambda*D/2 + a*c1*e^2)/(a_sq + b_sq), ...
          -(lambda*E/2 + b*c1*e^2)/(a_sq + b_sq)];
    F2 = [-(lambda*D/2 + a*c2*e^2)/(a_sq + b_sq), ...
          -(lambda*E/2 + b*c2*e^2)/(a_sq + b_sq)];
    L1 = @(x,y) a*x + b*y + c1;
    L2 = @(x,y) a*x + b*y + c2;
end


%% Function 3: plot
function plotConic(A, B, C, D, E, F, info, F1, F2, L1, L2)
% Plot the conic with its foci and directrices. For degenerate conics and
% conics without real points only the curve itself is drawn.

    f = @(x,y) A*x.^2 + B*x.*y + C*y.^2 + D*x + E*y + F;

    figure;
    hold on;
    drawImplicit(f);
    axis equal;
    title('Conic');

    if info.isDegenerate || info.isNoRealPoints
        safeLegend({'Curve'});
        return
    end

    if info.isCircle
        % Circle: F1 is the center; no directrix
        scatter(F1(1), F1(2), 'red', 'filled');
        safeLegend({'Curve', 'Center'});
    elseif isempty(F2)
        % Parabola: one focus and one directrix
        scatter(F1(1), F1(2), 'red', 'filled');
        drawImplicit(L1);
        safeLegend({'Curve', 'Focus', 'Directrix'});
    else
        % Ellipse or hyperbola: two foci and two directrices,
        % red for the first pair and blue for the second
        scatter(F1(1), F1(2), 'red', 'filled');
        scatter(F2(1), F2(2), 'blue', 'filled');
        drawImplicit(L1, 'red');
        drawImplicit(L2, 'blue');
        safeLegend({'Curve', 'Focus 1', 'Focus 2', 'Directrix 1', 'Directrix 2'});
    end
end


%% Helper: tolerance-based zero test
function tf = isZero(value, magnitude, tol)
% True when |value| <= tol * magnitude, where magnitude is the sum of the
% absolute values of the terms value is computed from. With tol = 0 this is
% the exact test value == 0.
    tf = abs(value) <= tol * magnitude;
end


%% Helper: robust call of legend
function safeLegend(labels)
% legend may raise an error when some graphics objects are empty (for
% example in Octave when contour draws nothing). The plot itself is kept.
    try
        legend(labels{:});
    catch
        % Ignore: the figure is still shown, only without a legend
    end
end


%% Helper: implicit curve plotting in MATLAB and Octave
function drawImplicit(f, color)
% Uses fimplicit when it is available; otherwise draws the zero contour of
% f on the square [-20,20]^2.
    if nargin < 2
        color = '';
    end
    if exist('fimplicit', 'builtin') || ...
       (exist('fimplicit', 'file') && ~isempty(which('fimplicit')))
        if isempty(color)
            fimplicit(f);
        else
            fimplicit(f, color);
        end
        return
    end
    [X, Y] = meshgrid(linspace(-20, 20, 400), linspace(-20, 20, 400));
    Z = arrayfun(f, X, Y);
    if isempty(color)
        contour(X, Y, Z, [0 0]);
    else
        contour(X, Y, Z, [0 0], 'LineColor', color);
    end
end


%% Helper: format a directrix as an equation
function s = formatLine(L)
% L = @(x,y) a*x + b*y + c. Recover (a,b,c) from three function values and
% print the equation "a x + b y + c = 0".
    c0 = L(0, 0);
    a  = L(1, 0) - c0;
    b  = L(0, 1) - c0;
    s  = sprintf('%.6f x + %.6f y + %.6f = 0', a, b, c0);
    s  = strrep(s, '+ -', '- ');
end
